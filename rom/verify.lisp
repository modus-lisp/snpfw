":" ; exec "${LISP:-sbcl}" --script "$0" "$@"
;;;; rom/verify.lisp -- what a guest's owner checks, with cl-sev-snp (pure Common Lisp) on $LISP (default sbcl; modus too):
;;;;
;;;;   rom/verify.lisp measure ROM KERNEL INITRD CMDLINE CPUS     print the launch measurement SEV-SNP must report
;;;;   rom/verify.lisp report REPORT CERT_CHAIN VCEK CRL MEASUREMENT REPORT_DATA MIN_TCB
;;;;                     the report (1184 bytes) is signed by that VCEK, the VCEK by AMD's ASK, the ASK by AMD's Milan
;;;;                     root key, whose certificate's SHA-256 is below; the report has the VCEK's chip and TCB, is from
;;;;                     VMPL 0, version 2 or later; its MEASUREMENT is the one given (from `measure`), its REPORT_DATA
;;;;                     the one given (the nonce the guest was asked to put there), both in hex; its policy is
;;;;                     $SNP_POLICY exactly (default 0x30000, QEMU's: SMT allowed, no debugging, no migration agent,
;;;;                     ABI 0.0 or later), so no bit the owner did not choose; it is signed by the VCEK, with the
;;;;                     chip ID unmasked (so it is bound to the VCEK's chip); and its reported and launch TCBs are
;;;;                     at least MIN_TCB in each of the boot loader, TEE, SNP and microcode levels (MIN_TCB as 16 hex
;;;;                     digits, byte 0 first, the way AMD's key server names a VCEK: Milan's 04000000000017d5 is boot
;;;;                     loader 4, TEE 0, SNP 0x17, microcode 0xd5).  CRL is AMD's revocation list for Milan
;;;;                     (.../vcek/v1/Milan/crl, DER): it must be signed by the same root key, be current (from its
;;;;                     thisUpdate to its nextUpdate, by this machine's clock), and list neither the ASK nor the VCEK.
;;;;                     It is the root key's list, so of the ASKs, the keys that sign VCEKs; a VCEK's certificate
;;;;                     names no list, so do not expect one chip's stolen key to show up here.
;;;;                     Fetch it afresh: an older list that has not run out yet is accepted.
;;;;
;;;; Exit 0 only if it holds.  $CL_SEV_SNP is cl-sev-snp's directory, $MODUS_LISP the one its dependencies are under.

(require :asdf)
(defun dir (var default)
  (let ((s (or (uiop:getenv var) (namestring (merge-pathnames default (user-homedir-pathname))))))
    (if (char= (char s (1- (length s))) #\/) s (concatenate 'string s "/"))))
(let ((ws (dir "MODUS_LISP" "modus-lisp/")))
  (asdf:initialize-source-registry
   `(:source-registry (:directory ,(dir "CL_SEV_SNP" "cl-sev-snp/")) (:directory ,(concatenate 'string ws "cram/"))
                      (:directory ,(concatenate 'string ws "json-simple/")) (:directory ,(concatenate 'string ws "natrium/"))
                      :ignore-inherited-configuration)))
(handler-bind ((warning #'muffle-warning))
  (let ((*standard-output* (make-broadcast-stream))) (asdf:load-system "cl-sev-snp")))

;;; ARK-Milan, from AMD's key server.
(defparameter *milan-ark* "69d063b45344d26a2e94e1f4210de49ef555308287d4c174445c95639a540bcd")

(defun octets (path)
  (unless (probe-file path) (error "there is no file ~a" path))
  (funcall (find-symbol "READ-FILE-OCTETS" "CL-SEV-SNP") path))
(defun snp (name &rest args) (apply (find-symbol name "CL-SEV-SNP") args))
(defun hex (v) (snp "HEX-STRING" v))

(defun print-measurement (rom kernel initrd cmdline cpus)
  (let ((sig (cdr (assoc "EPYC-Milan" (symbol-value (find-symbol "+VCPU-SIGNATURES+" "CL-SEV-SNP")) :test #'string=))))
    (format t "~a~%" (hex (snp "SNP-LAUNCH-MEASUREMENT" :ovmf-octets (octets rom) :kernel-sha256 (snp "SHA256" (octets kernel))
                               :initrd-sha256 (snp "SHA256" (octets initrd)) :cmdline cmdline
                               :vcpus (parse-integer cpus) :vcpu-signature sig)))
    t))

(defun le (v s n) (let ((x 0)) (loop for i from (+ s n -1) downto s do (setf x (+ (* x 256) (aref v i)))) x))
(defun unhex (s n what)
  (unless (and (= (length s) (* 2 n)) (every (lambda (c) (digit-char-p c 16)) s))
    (error "~a must be ~d hex digits" what (* 2 n)))
  (let ((v (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n v) (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

;;; Bytes 0, 1, 6, 7 of a Milan TCB: boot loader, TEE, SNP, microcode.
(defparameter *tcb-parts* '((0 . "boot loader") (1 . "TEE") (6 . "SNP") (7 . "microcode")))

(defun report-fields (v measurement data min-tcb)
  "What the report's own fields must be, beyond the signature: a list of failures."
  (let ((failures '()) (policy (let ((p (uiop:getenv "SNP_POLICY"))) (if (and p (plusp (length p)))
                                                                          (parse-integer p :start (if (search "0x" p) 2 0) :radix 16)
                                                                          #x30000)))
        (min (unhex min-tcb 8 "MIN_TCB")))
    (flet ((fail (fmt &rest args) (push (apply #'format nil fmt args) failures)))
      (unless (>= (le v 0 4) 2) (fail "report version ~d, not 2 or later" (le v 0 4)))
      (unless (equalp (subseq v #x90 #xc0) (unhex measurement 48 "MEASUREMENT"))
        (fail "measurement ~a, not the one expected" (hex (subseq v #x90 #xc0))))
      (unless (equalp (subseq v #x50 #x90) (unhex data 64 "REPORT_DATA"))
        (fail "report_data ~a, not the one asked for" (hex (subseq v #x50 #x90))))
      (unless (= (le v 8 8) policy) (fail "policy #x~x, not #x~x" (le v 8 8) policy))
      ;; byte 0x48: bit 1 MASK_CHIP_KEY, bits 4:2 SIGNING_KEY (0 the VCEK); the chip ID must be there to bind to the VCEK
      (unless (zerop (ldb (byte 4 1) (aref v #x48))) (fail "signing key field #x~x: not the VCEK, unmasked" (aref v #x48)))
      (when (every #'zerop (subseq v #x1a0 #x1e0)) (fail "the chip ID is masked (all zeros)"))
      (loop for (at . name) in '((#x180 . "reported") (#x1f0 . "launch"))
            do (loop for (i . part) in *tcb-parts*
                     unless (>= (aref v (+ at i)) (aref min i))
                       do (fail "~a TCB: ~a level ~d, below ~d" name part (aref v (+ at i)) (aref min i)))))
    (nreverse failures)))

(defun check-report (path chain vcek crl measurement data min-tcb)
  (destructuring-bind (ask ark) (snp "PEM-TO-DER-LIST" (map 'string #'code-char (octets chain)))
    (let* ((root (hex (snp "SHA256" ark))) (v (octets path)) (r (snp "PARSE-SNP-REPORT" v)))
      (cond ((string/= root *milan-ark*) (format t "the chain's root is not AMD's Milan key: ~a~%" root) nil)
            ((/= (length v) 1184) (format t "the report is ~d bytes, not 1184~%" (length v)) nil)
            (t (multiple-value-bind (ok failures) (snp "VERIFY-SNP-REPORT" r ark ask (octets vcek) :crl-der (octets crl))
                 (let ((all (append failures (report-fields (coerce v '(simple-array (unsigned-byte 8) (*)))
                                                            (string-downcase measurement) (string-downcase data) min-tcb))))
                   (if (and ok (null all))
                       (format t "signed by the VCEK of chip ~a..., up to AMD's Milan root key, not revoked; measurement, report_data, ~
                                  policy and TCB as expected~%" (subseq (hex (snp "SNP-REPORT-CHIP-ID" r)) 0 16))
                       (format t "does not verify: ~{~a~^; ~}~%" all))
                   (and ok (null all)))))))))

(let* ((args (uiop:command-line-arguments)) (verb (first args)))
  (finish-output)
  (uiop:quit
   (if (handler-case (cond ((and (equal verb "measure") (= 6 (length args))) (apply #'print-measurement (rest args)))
                           ((and (equal verb "report") (= 8 (length args))) (apply #'check-report (rest args)))
                           (t (format t "usage: rom/verify.lisp measure ROM KERNEL INITRD CMDLINE CPUS | report REPORT CERT_CHAIN VCEK CRL MEASUREMENT REPORT_DATA MIN_TCB~%")))
         (error (e) (format t "error: ~a~%" e) nil))
       0 1)))
