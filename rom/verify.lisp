":" ; exec "${LISP:-sbcl}" --script "$0" "$@"
;;;; rom/verify.lisp -- what a guest's owner checks, with cl-sev-snp (pure Common Lisp) on $LISP (default sbcl; modus too):
;;;;
;;;;   rom/verify.lisp measure ROM KERNEL INITRD CMDLINE CPUS     print the launch measurement SEV-SNP must report
;;;;   rom/verify.lisp report REPORT CERT_CHAIN VCEK              the report (1184 bytes) is signed by that VCEK, the VCEK by
;;;;                     AMD's ASK, the ASK by AMD's Milan root key, whose certificate's SHA-256 is below; and the report
;;;;                     has the VCEK's chip and TCB, is from VMPL 0, and its guest cannot be debugged.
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

(defun octets (path) (funcall (find-symbol "READ-FILE-OCTETS" "CL-SEV-SNP") path))
(defun snp (name &rest args) (apply (find-symbol name "CL-SEV-SNP") args))
(defun hex (v) (snp "HEX-STRING" v))

(defun print-measurement (rom kernel initrd cmdline cpus)
  (let ((sig (cdr (assoc "EPYC-Milan" (symbol-value (find-symbol "+VCPU-SIGNATURES+" "CL-SEV-SNP")) :test #'string=))))
    (format t "~a~%" (hex (snp "SNP-LAUNCH-MEASUREMENT" :ovmf-octets (octets rom) :kernel-sha256 (snp "SHA256" (octets kernel))
                               :initrd-sha256 (snp "SHA256" (octets initrd)) :cmdline cmdline
                               :vcpus (parse-integer cpus) :vcpu-signature sig)))
    t))

(defun check-report (path chain vcek)
  (destructuring-bind (ask ark) (snp "PEM-TO-DER-LIST" (map 'string #'code-char (octets chain)))
    (let ((root (hex (snp "SHA256" ark))) (r (snp "PARSE-SNP-REPORT" (octets path))))
      (cond ((string/= root *milan-ark*) (format t "the chain's root is not AMD's Milan key: ~a~%" root) nil)
            (t (multiple-value-bind (ok failures) (snp "VERIFY-SNP-REPORT" r ark ask (octets vcek))
                 (if ok
                     (format t "signed by the VCEK of chip ~a..., up to AMD's Milan root key~%" (subseq (hex (snp "SNP-REPORT-CHIP-ID" r)) 0 16))
                     (format t "does not verify: ~{~a~^; ~}~%" failures))
                 ok))))))

(let* ((args (uiop:command-line-arguments)) (verb (first args)))
  (finish-output)
  (uiop:quit
   (if (handler-case (cond ((and (equal verb "measure") (= 6 (length args))) (apply #'print-measurement (rest args)))
                           ((and (equal verb "report") (= 4 (length args))) (apply #'check-report (rest args)))
                           (t (format t "usage: rom/verify.lisp measure ROM KERNEL INITRD CMDLINE CPUS | report REPORT CERT_CHAIN VCEK~%")))
         (error (e) (format t "error: ~a~%" e) nil))
       0 1)))
