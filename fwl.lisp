;;;; fwl.lisp -- FWL, a small C-like language in Lisp syntax for the SEV-SNP firmware.
;;;;
;;;; One source, two outputs:
;;;;   - Lean 4 definitions (a shallow embedding in Snpfw.Machine's monad M), which the proofs
;;;;     are about (lean/Snpfw/Gen);
;;;;   - the same program as a Lean AST (lean/Snpfw/Deep), which the verified compiler in
;;;;     lean/Snpfw/Fwl compiles to the x86-64 that runs.
;;;; Lean proves the two agree (lean/Snpfw/Equiv) and the compiler correct (Fwl/Correct,
;;;; Fwl/Program, Linked); this file only parses, checks and prints.
;;;;
;;;; The language is deliberately small; every feature is something the proofs must carry:
;;;;   values     u64 (wrapping arithmetic), bool (conditions only)
;;;;   bindings   LET (immutable; no assignment to locals)
;;;;   control    IF / WHEN / UNLESS, counted FOR loops (no general WHILE: every loop has a
;;;;              bound fixed at entry, so every procedure terminates by construction), FAIL
;;;;   loops      FOLD: a counted loop that carries variables (C's mutable locals, as values)
;;;   calls      to other DEFPROCs (no recursion: a procedure may only call ones defined above it)
;;;   pure       DEFPURE functions (one expression, no effects) and DEFTABLE constant tables:
;;;              in Lean they are ordinary functions, so proofs about them are equations
;;;;   effects    the primitives in *PRIMS*; nothing else touches the machine
;;;; No Modus runtime, no allocation, no closures, no pointers into a heap.
;;;;
;;;; Usage (SBCL):
;;;;   sbcl --script snpfw/fwl.lisp lean SRC.fw MODULE OUT.lean
;;;;   sbcl --script snpfw/fwl.lisp deep SRC.fw MODULE OUT.lean   (the AST, for the Lean compiler)

(defpackage :fwl (:use :cl))
(in-package :fwl)

;;; ------------------------------------------------------------------ the unit
(defstruct proc name params ret body pure from) ; params: symbols (all u64); ret :u64 / :unit;
                                                ; FROM: the unit it was imported from, or NIL

(defvar *consts*)                           ; name -> integer
(defvar *procs*)                            ; list, in definition order (DEFPUREs too)
(defvar *tables*)                           ; name -> list of u64, in definition order
(defvar *imports*)                          ; unit names imported, in order (strings)

;; Primitives: name -> (arity result-type lean-name asm-name)
;; Each is an assumption about the machine, stated in Snpfw/Machine.lean.
(defparameter *prims*
  '((vmgexit-msr 1 :u64 "Prim.vmgexitMsr" "fw_prim_vmgexit_msr")  ; WRMSR GHCB; VMGEXIT; RDMSR GHCB
    (pvalidate   3 :u64 "Prim.pvalidate"   "fw_prim_pvalidate")  ; RAX gpa, ECX size, EDX validate
    (load8       1 :u64 "Prim.load8"       "fw_prim_load8")      ; MOVZX r, BYTE [a]
    (load64      1 :u64 "Prim.load64"      "fw_prim_load64")     ; MOV r, [a]
    (store8      2 :unit "Prim.store8"     "fw_prim_store8")     ; MOV BYTE [a], r
    (store64     2 :unit "Prim.store64"    "fw_prim_store64")    ; MOV [a], r
    (io-out      3 :unit "Prim.ioOut"      "fw_prim_io_out")     ; OUT width, port, value (GHCB IOIO)
    (io-in       2 :u64 "Prim.ioIn"        "fw_prim_io_in")      ; IN width, port (GHCB IOIO)
    (handover    2 :unit "Prim.handover"   "fw_prim_handover"))) ; jump to the kernel, RSI = bp

(defparameter *binops*
  '((+ "+") (- "-") (* "*") (bit-and "&&&") (bit-or "|||") (bit-xor "^^^")
    (shl "<<<") (shr ">>>")))
(defparameter *cmps*
  '((= "==" "sete") (/= "!=" "setne") (< "<" "setb") (<= "<=" "setbe")
    (> ">" "seta") (>= ">=" "setae")))

(defun fwl-error (fmt &rest args)
  (error "FWL: ~?" fmt args))

(defun read-unit (path)
  (let ((*package* (find-package :fwl))
        (*read-eval* nil))
    (with-open-file (in path)
      (loop for form = (read in nil :eof)
            until (eq form :eof) collect form))))

(defun import-unit (path name)
  "The procedures of unit NAME (NAME.fw beside PATH), marked as imported.  Its own imports,
constants and tables stay its own: only procedures cross a unit boundary."
  (let ((file (merge-pathnames (make-pathname :name (string-downcase (string name)) :type "fw")
                               path)))
    (let ((procs (let ((*consts* nil) (*procs* nil) (*tables* nil) (*imports* nil))
                   (load-unit file)
                   (remove-if #'proc-from *procs*))))
      (dolist (p procs)
        (when (find-proc (proc-name p)) (fwl-error "~A imported twice" (proc-name p)))
        (setf (proc-from p) (string-downcase (string name)))
        (setf *procs* (append *procs* (list p)))))))

(defun load-unit (path)
  (setf *consts* (make-hash-table) *procs* '() *tables* '() *imports* '())
  (dolist (f (read-unit path))
    (unless (consp f) (fwl-error "toplevel ~S" f))
    (ecase (first f)
      (import
       (destructuring-bind (name) (rest f)
         (when (remove-if (function proc-from) *procs*) (fwl-error "import ~A: imports come first" name))
         (setf *imports* (append *imports* (list (string-downcase (string name)))))
         (import-unit path name)))
      (defconst
       (destructuring-bind (name value) (rest f)
         (unless (and (integerp value) (<= 0 value (1- (expt 2 64))))
           (fwl-error "constant ~A is not a u64" name))
         (setf (gethash name *consts*) value)))
      (deftable
       (destructuring-bind (name values) (rest f)
         (unless (every (lambda (v) (and (integerp v) (<= 0 v (1- (expt 2 64))))) values)
           (fwl-error "table ~A: values must be u64 literals" name))
         (setf *tables* (append *tables* (list (cons name values))))))
      (defpure
       (destructuring-bind (name params body) (rest f)
         (let ((p (make-proc :name name :pure t :ret :u64 :body (list body)
                             :params (mapcar #'first params))))
           (when (find-proc name) (fwl-error "~A defined twice" name))
           (setf *procs* (append *procs* (list p)))
           (check-proc p)
           (when (or (effectful-p body) (impure-form-p body))
             (fwl-error "defpure ~A: the body must be one pure expression" name)))))
      (defproc
       (destructuring-bind (name params ret &rest body) (rest f)
         (let ((p (make-proc :name name
                             :params (mapcar (lambda (b) (destructuring-bind (v ty) b
                                                           (unless (eq ty 'u64)
                                                             (fwl-error "~A: param ~A" name v))
                                                           v))
                                             params)
                             :ret (ecase ret (u64 :u64) (unit :unit))
                             :body body)))
           (when (find-proc name) (fwl-error "~A defined twice" name))
           (setf *procs* (append *procs* (list p)))
           (check-proc p))))))
  *procs*)

(defun find-proc (name) (find name *procs* :key #'proc-name))
(defun find-table (name) (assoc name *tables*))
(defun pure-call-p (op) (let ((p (find-proc op))) (and p (proc-pure p))))
(defun impure-form-p (e)
  (and (consp e)
       (or (member (first e) '(for fold when unless next))
           (some #'impure-form-p (rest e)))))
(defun find-prim (name) (assoc name *prims*))

;;; ------------------------------------------------------------------ checking
;;; TYPE-OF-EXPR returns :u64, :bool, :unit or :any (FAIL).  EFFECTFUL-P says whether an
;;; expression may touch the machine or fail; the generators need it for evaluation order.

(defvar *checking*)                         ; the proc being checked (calls must be to earlier ones)

(defun check-proc (p)
  (let ((*checking* p))
    (let ((ty (check-body (proc-body p) (proc-params p))))
      (unless (or (eq ty :any) (eq ty (proc-ret p))
                  (eq (proc-ret p) :unit))
        (fwl-error "~A returns ~A, declared ~A" (proc-name p) ty (proc-ret p))))))

(defvar *fold-arity* nil)                   ; inside a fold's step: how many values NEXT takes

(defun check-body (forms env)
  (when (null forms) (fwl-error "~A: empty body" (proc-name *checking*)))
  (let ((ty nil))
    (loop for (f . more) on forms
          do (setf ty (check-expr f env))
             (when (and more (eq ty :next)) (fwl-error "next must be the last thing a step does")))
    ty))

(defun check-no-next (ty what)
  (when (eq ty :next) (fwl-error "next inside ~A" what))
  ty)

(defun unify (a b)
  (cond ((eq a :any) b) ((eq b :any) a) ((eq a b) a)
        (t (fwl-error "branches have types ~A and ~A" a b))))

(defun check-expr (e env)
  (cond
    ((integerp e)
     (unless (<= 0 e (1- (expt 2 64))) (fwl-error "literal ~A" e)) :u64)
    ((symbolp e)
     (cond ((member e env) :u64)
           ((nth-value 1 (gethash e *consts*)) :u64)
           (t (fwl-error "~A: unbound ~A" (proc-name *checking*) e))))
    ((not (consp e)) (fwl-error "form ~S" e))
    (t
     (let ((op (first e)) (args (rest e)))
       (cond
         ((assoc op *binops*)
          (check-args op args 2 env :u64) :u64)
         ((assoc op *cmps*)
          (check-args op args 2 env :u64) :bool)
         ((eq op 'not) (check-args op args 1 env :bool) :bool)
         ((member op '(and or))
          (check-args op args 2 env :bool) :bool)
         ((eq op 'let)
          (destructuring-bind (bindings &rest body) args
            (let ((new env))
              (dolist (b bindings)
                (destructuring-bind (v init) b
                  (unless (eq (check-expr init new) :u64) (fwl-error "let ~A: not u64" v))
                  (when (or (member v new) (nth-value 1 (gethash v *consts*)))
                    (fwl-error "let ~A shadows" v))
                  (push v new)))
              (check-body body new))))
         ((eq op 'if)
          (destructuring-bind (c a b) args
            (unless (eq (check-expr c env) :bool) (fwl-error "if: condition not bool"))
            (unify (check-expr a env) (check-expr b env))))
         ((member op '(when unless))
          (unless (eq (check-expr (first args) env) :bool) (fwl-error "~A: not bool" op))
          (check-no-next (check-body (rest args) env) op)
          :unit)
         ((eq op 'next)
          (unless *fold-arity* (fwl-error "next outside a fold's step"))
          (check-args op args *fold-arity* env :u64)
          :next)
         ((eq op 'for)
          (destructuring-bind ((v from below) &rest body) args
            (unless (and (eq (check-expr from env) :u64) (eq (check-expr below env) :u64))
              (fwl-error "for: bounds"))
            (when (member v env) (fwl-error "for ~A shadows" v))
            (check-no-next (check-body body (cons v env)) "for")
            :unit))
         ((eq op 'tref)
          (destructuring-bind (name idx) args
            (unless (find-table name) (fwl-error "tref: no table ~A" name))
            (unless (eq (check-expr idx env) :u64) (fwl-error "tref: index"))
            :u64))
         ((eq op 'fold)
          (destructuring-bind ((v from below) carried (step-kw &rest step) &rest rest) args
            (unless (eq step-kw 'step) (fwl-error "fold: expected (step ... (next ...))"))
            (unless (and (eq (check-expr from env) :u64) (eq (check-expr below env) :u64))
              (fwl-error "fold: bounds"))
            (let ((names (mapcar #'first carried)))
              (dolist (c carried)
                (unless (eq (check-expr (second c) env) :u64) (fwl-error "fold: init ~A" (first c)))
                (when (or (member (first c) env) (eq (first c) v)) (fwl-error "fold ~A shadows" (first c))))
              (when (member v env) (fwl-error "fold ~A shadows" v))
              (unless (eq (let ((*fold-arity* (length names)))
                            (check-body step (append (list v) names env)))
                          :next)
                (fwl-error "fold: every path through the step must end in (next ~D values)"
                           (length names)))
              (when (null rest) (fwl-error "fold: nothing uses the result"))
              (check-body rest (append names env)))))
         ((eq op 'fail)
          (unless (and (= (length args) 1) (integerp (first args)) (< 0 (first args) 256))
            (fwl-error "fail takes a literal code 1..255"))
          :any)
         ((find-prim op)
          (destructuring-bind (arity ty &rest _) (rest (find-prim op))
            (declare (ignore _))
            (check-args op args arity env :u64) ty))
         ((find-proc op)
          (let ((p (find-proc op)))
            (check-args op args (length (proc-params p)) env :u64)
            (proc-ret p)))
         ((eq op (proc-name *checking*)) (fwl-error "~A: recursion" op))
         (t (fwl-error "~A: unknown operator ~A" (proc-name *checking*) op)))))))

(defun check-args (op args n env ty)
  (unless (= (length args) n) (fwl-error "~A takes ~D arguments" op n))
  (dolist (a args)
    (unless (eq (check-expr a env) ty) (fwl-error "~A: argument ~S is not ~A" op a ty)))
  (when (some #'effectful-p (nthcdr 6 args))
    ;; the x86 code evaluates stack arguments (the 7th on) first, right to left
    (fwl-error "~A: arguments after the sixth may not have effects" op))
  (when (and (member op '(and or)) (effectful-p (second args)))
    ;; Lean's (← ...) would hoist it out of the short circuit; keep the rule simple.
    (fwl-error "~A: the right operand may not have effects" op)))

(defun effectful-p (e)
  (cond ((atom e) nil)
        ((or (find-prim (first e)) (and (find-proc (first e)) (not (pure-call-p (first e))))
             (eq (first e) 'fail))
         t)
        (t (some #'effectful-p (rest e)))))

;;; ------------------------------------------------------------------ Lean
;;; Expressions become (values BINDINGS TERM): monadic bindings to run first, in source
;;; order, then a pure term.  That is A-normal form, so evaluation order is explicit and
;;; matches the x86 code's left-to-right order.

(defun lean-name (sym)
  (when (eql 0 (search "FWL-" (symbol-name sym)))
    (fwl-error "~A: names starting FWL- are the generator's" sym))
  (substitute #\_ #\- (string-downcase (symbol-name sym))))
(defun lean-lit (n) (format nil "(0x~X : UInt64)" n))

(defvar *tmp*)
(defun tmp () (format nil "fwl_t~D" (incf *tmp*)))
(defvar *lean-env* '())                     ; variables in scope, innermost first
(defvar *aux-defs*)                         ; loop bodies, emitted as their own definitions
(defvar *aux-count*)
(defvar *lean-proc*)

(defun lean-expr (e)
  "-> (values bindings term).  Bindings are strings (do-lines)."
  (cond
    ((integerp e) (values '() (lean-lit e)))
    ((symbolp e) (values '() (lean-name e)))
    (t
     (let ((op (first e)) (args (rest e)))
       (cond
         ((or (assoc op *binops*) (assoc op *cmps*))
          (multiple-value-bind (b1 t1) (lean-expr (first args))
            (multiple-value-bind (b2 t2) (lean-expr (second args))
              (values (append b1 b2)
                      ;; = and /= are BEq (Bool); the orders are Props, made Bool by DECIDE
                      (format nil (if (member op '(< <= > >=)) "(decide (~A ~A ~A))" "(~A ~A ~A)")
                              t1 (second (or (assoc op *binops*) (assoc op *cmps*))) t2)))))
         ((eq op 'not)
          (multiple-value-bind (b1 t1) (lean-expr (first args))
            (values b1 (format nil "(!~A)" t1))))
         ((member op '(and or))         ; right operand is pure (checked)
          (multiple-value-bind (b1 t1) (lean-expr (first args))
            (multiple-value-bind (b2 t2) (lean-expr (second args))
              (declare (ignore b2))
              (values b1 (format nil "(~A ~A ~A)" t1 (if (eq op 'and) "&&" "||") t2)))))
         ((find-prim op)
          (lean-call (fourth (find-prim op)) args))
         ((pure-call-p op)
          (let ((binds '()) (terms '()))
            (dolist (a args)
              (multiple-value-bind (b tm) (lean-expr a)
                (setf binds (append binds b))
                (push tm terms)))
            (values binds (format nil "(~A~{ ~A~})" (lean-name op) (reverse terms)))))
         ((eq op 'tref)
          (multiple-value-bind (b tm) (lean-expr (second args))
            (values b (format nil "(~A.getD (~A).toNat 0)" (lean-name (first args)) tm))))
         ((find-proc op)
          (lean-call (lean-name op) args))
         ((eq op 'fail)
          (let ((v (tmp)))
            (values (list (format nil "let ~A ← Prim.fail ~D" v (first args))) v)))
         ((member op '(let if when unless for fold))
          ;; a compound form in expression position: run it as a nested do block
          (let ((v (tmp)))
            (values (list (format nil "let ~A ← (do~%~{~A~%~})" v
                                  (mapcar (lambda (l) (format nil "    ~A" l))
                                          (lean-block (list e) t))))
                    v)))
         (t (fwl-error "lean: ~S" e)))))))

(defun lean-call (fn args)
  (let ((binds '()) (terms '()))
    (dolist (a args)
      (multiple-value-bind (b tm) (lean-expr a)
        (setf binds (append binds b))
        (push tm terms)))
    (let ((v (tmp)))
      (values (append binds (list (format nil "let ~A ← ~A~{ ~A~}" v fn (reverse terms))))
              v))))

(defun indent (lines &optional (n 2))
  (mapcar (lambda (l) (format nil "~vA~A" n "" l)) lines))

(defun lean-seq (forms value-p)
  "Do-lines for FORMS; if VALUE-P the last line yields the last form's value."
  (loop for (f . more) on forms
        append (lean-stmt f (and (null more) value-p) (null more))))

(defun lean-block (forms value-p)
  "LEAN-SEQ, closed with pure () when no value is wanted."
  (append (lean-seq forms value-p) (if value-p '() (list "pure ()"))))

(defun lean-stmt (f want-value last)
  (declare (ignorable last))
  (cond
    ((and (consp f) (eq (first f) 'let))
     (let ((lines '()))
       (let ((*lean-env* *lean-env*))
         (dolist (b (second f))
           (multiple-value-bind (bs tm) (lean-expr (second b))
             (setf lines (append lines bs (list (format nil "let ~A := ~A" (lean-name (first b)) tm)))))
           (push (first b) *lean-env*))
         ;; the body continues in the same do block: bindings scope over the rest
         (append lines (lean-seq (cddr f) want-value)))))
    ((and (consp f) (eq (first f) 'if))
     (multiple-value-bind (bs tm) (lean-expr (second f))
       (append bs
               (list (format nil "if ~A then do" tm))
               (indent (lean-block (list (third f)) want-value) 4)
               (list "else do")
               (indent (lean-block (list (fourth f)) want-value) 4))))
    ((and (consp f) (member (first f) '(when unless)))
     (multiple-value-bind (bs tm) (lean-expr (second f))
       (append bs
               (list (format nil "if ~A then do" (if (eq (first f) 'when) tm (format nil "(!~A)" tm))))
               (indent (lean-block (cddr f) nil) 4)
               (list "else pure ()")
               (if want-value (list "pure ()") '()))))
    ((and (consp f) (eq (first f) 'for))
     (destructuring-bind ((v from below) &rest body) (rest f)
       (multiple-value-bind (b1 t1) (lean-expr from)
         (multiple-value-bind (b2 t2) (lean-expr below)
           ;; The body is its own definition, over the variables in scope and the index, so
           ;; a proof about the loop is a proof about one iteration plus FORRANGE's induction.
           (let* ((env (reverse *lean-env*))
                  (name (format nil "~A.loop~D" (lean-name *lean-proc*) (incf *aux-count*)))
                  (body-lines (let ((*lean-env* (cons v *lean-env*)) (*tmp* 0))
                                (lean-block body nil))))
             (push (format nil "def ~A~{ (~A : UInt64)~} (~A : UInt64) : M Unit := do~%~{  ~A~%~}"
                           name (mapcar #'lean-name env) (lean-name v) body-lines)
                   *aux-defs*)
             (append b1 b2
                     (list (format nil "forRange ~A ~A (~A~{ ~A~})" t1 t2 name
                                   (mapcar #'lean-name env)))
                     (if want-value (list "pure ()") '())))))))
    ((and (consp f) (eq (first f) 'fold))
     (destructuring-bind ((v from below) carried (step-kw &rest step) &rest rest) (rest f)
       (declare (ignore step-kw))
       (multiple-value-bind (b1 t1) (lean-expr from)
         (multiple-value-bind (b2 t2) (lean-expr below)
           (let* ((names (mapcar #'first carried))
                  (env (reverse *lean-env*))
                  (n (length names))
                  (ty (format nil "~{~A~^ × ~}" (make-list n :initial-element "UInt64")))
                  (pat (if (= n 1) (lean-name (first names))
                           (format nil "(~{~A~^, ~})" (mapcar #'lean-name names))))
                  (name (format nil "~A.fold~D" (lean-name *lean-proc*) (incf *aux-count*)))
                  (init-binds '()) (init-terms '()))
             (dolist (c carried)
               (multiple-value-bind (b tm) (lean-expr (second c))
                 (setf init-binds (append init-binds b))
                 (push tm init-terms)))
             (let ((body-lines
                     (let ((*lean-env* (append (reverse names) (list v) *lean-env*)) (*tmp* 0))
                       (append (list (format nil "let ~A := st" pat))
                               (lean-seq step t)))))
               (push (format nil "def ~A~{ (~A : UInt64)~} (~A : UInt64) (st : ~A) : M (~A) := do~%~{  ~A~%~}"
                             name (mapcar #'lean-name env) (lean-name v) ty ty body-lines)
                     *aux-defs*)
               (append b1 b2 init-binds
                       (list (format nil "let ~A ← forFold ~A ~A ~A (~A~{ ~A~})" pat t1 t2
                                     (if (= n 1) (first init-terms)
                                         (format nil "(~{~A~^, ~})" (reverse init-terms)))
                                     name (mapcar #'lean-name env)))
                       (let ((*lean-env* (append (reverse names) *lean-env*)))
                         (lean-seq rest want-value)))))))))
    ((and (consp f) (eq (first f) 'next))
     (let ((binds '()) (terms '()))
       (dolist (x (rest f))
         (multiple-value-bind (b tm) (lean-expr x)
           (setf binds (append binds b))
           (push tm terms)))
       (append binds (list (format nil "pure ~A" (if (= (length terms) 1) (first terms)
                                                     (format nil "(~{~A~^, ~})" (reverse terms))))))))
    ((and (consp f) (eq (first f) 'fail))
     (list (format nil "Prim.fail ~D" (second f))))
    (t
     (multiple-value-bind (bs tm) (lean-expr f)
       (append bs (if want-value (list (format nil "pure ~A" tm)) '()))))))

(defun lean-pure (e)
  "A pure expression as a Lean term (DEFPURE bodies)."
  (cond
    ((integerp e) (lean-lit e))
    ((symbolp e) (lean-name e))
    (t
     (let ((op (first e)) (args (rest e)))
       (cond
         ((assoc op *binops*)
          (format nil "(~A ~A ~A)" (lean-pure (first args)) (second (assoc op *binops*))
                  (lean-pure (second args))))
         ((member op '(< <= > >=))
          (format nil "(decide (~A ~A ~A))" (lean-pure (first args)) (second (assoc op *cmps*))
                  (lean-pure (second args))))
         ((assoc op *cmps*)
          (format nil "(~A ~A ~A)" (lean-pure (first args)) (second (assoc op *cmps*))
                  (lean-pure (second args))))
         ((eq op 'not) (format nil "(!~A)" (lean-pure (first args))))
         ((member op '(and or))
          (format nil "(~A ~A ~A)" (lean-pure (first args)) (if (eq op 'and) "&&" "||")
                  (lean-pure (second args))))
         ((eq op 'let)
          (format nil "(~{let ~A := ~A; ~}~A)"
                  (loop for (v x) in (second e) append (list (lean-name v) (lean-pure x)))
                  (if (cdddr e) (fwl-error "defpure: one expression") (lean-pure (third e)))))
         ((eq op 'if)
          (format nil "(if ~A then ~A else ~A)" (lean-pure (first args)) (lean-pure (second args))
                  (lean-pure (third args))))
         ((eq op 'tref)
          (format nil "(~A.getD (~A).toNat 0)" (lean-name (first args)) (lean-pure (second args))))
         ((pure-call-p op)
          (format nil "(~A~{ ~A~})" (lean-name op) (mapcar #'lean-pure args)))
         (t (fwl-error "lean-pure: ~S" e)))))))

(defun emit-lean (out module)
  (format out "-- GENERATED by snpfw/fwl.lisp from the FWL source.  Do not edit.~%")
  (let ((prefix (subseq module 0 (1+ (or (position #\. module :from-end t) -1))))
        (mods (mapcar (lambda (u) (string-capitalize u)) *imports*)))
    (format out "import Snpfw.Machine~%~{import ~A~%~}~%set_option linter.unusedVariables false~%~%namespace ~A~%open Snpfw~{ ~A~}~%~%"
            (mapcar (lambda (m) (concatenate 'string prefix m)) mods) module
            (mapcar (lambda (m) (concatenate 'string prefix m)) mods)))
  (maphash (lambda (k v) (format out "def ~A : UInt64 := ~A~%" (lean-name k) (lean-lit v)))
           *consts*)
  (dolist (tb *tables*)
    (format out "~%def ~A : Array UInt64 := #[~{~A~^, ~}]~%" (lean-name (car tb))
            (mapcar (lambda (v) (format nil "0x~X" v)) (cdr tb))))
  (terpri out)
  (dolist (p (remove-if (lambda (p) (or (proc-from p) (not (proc-pure p)))) *procs*))
    (format out "def ~A~{ (~A : UInt64)~} : UInt64 :=~%  ~A~%~%"
            (lean-name (proc-name p)) (mapcar #'lean-name (proc-params p))
            (lean-pure (first (proc-body p)))))
  (dolist (p (remove-if (lambda (p) (or (proc-from p) (proc-pure p))) *procs*))
    (let* ((*tmp* 0) (*aux-defs* '()) (*aux-count* 0) (*lean-proc* (proc-name p))
           (*lean-env* (reverse (proc-params p)))
           (lines (lean-block (proc-body p) (eq (proc-ret p) :u64))))
      (format out "~{~A~%~}" (reverse *aux-defs*))
      (format out "def ~A~{ (~A : UInt64)~} : M ~A := do~%~{  ~A~%~}~%"
              (lean-name (proc-name p))
              (mapcar #'lean-name (proc-params p))
              (if (eq (proc-ret p) :u64) "UInt64" "Unit")
              lines)))
  (format out "end ~A~%" module))

;;; ------------------------------------------------------------------ deep (Lean AST)
;;; The AST as Lean data (Snpfw.Fwl.Syntax), which the verified compiler in Lean compiles.
;;; Constants are inlined; a call carries the callee's definition (Snpfw.Deep.<Unit>.<proc>).

(defun asm-name (sym) (format nil "fw_~A" (lean-name sym)))  ; a procedure's symbol

(defvar *deep-module*)                      ; this unit's module, for calls to its own procs
(defvar *deep-prefix*)                      ; "Snpfw.Deep."

(defun deep-lit (n) (format nil "(.lit 0x~X)" n))
(defun deep-str (sym) (format nil "\"~A\"" (lean-name sym)))
(defun deep-binop (op)
  (ecase op (+ ".add") (- ".sub") (* ".mul") (bit-and ".and") (bit-or ".or") (bit-xor ".xor")
            (shl ".shl") (shr ".shr")))
(defun deep-cmpop (op)
  (ecase op (= ".eq") (/= ".ne") (< ".lt") (<= ".le") (> ".gt") (>= ".ge")))
(defun deep-prim (op)
  (ecase op (vmgexit-msr ".vmgexitMsr") (pvalidate ".pvalidate") (load8 ".load8")
            (load64 ".load64") (store8 ".store8") (store64 ".store64") (io-out ".ioOut")
            (io-in ".ioIn") (handover ".handover")))
(defun deep-proc-ref (p)
  (format nil "~A.~A" (if (proc-from p)
                          (concatenate 'string *deep-prefix* (string-capitalize (proc-from p)))
                          *deep-module*)
          (lean-name (proc-name p))))

(defun deep-args (args env)
  (if (null args) ".nil"
      (format nil "(.cons ~A ~A)" (deep-expr (first args) env) (deep-args (rest args) env))))

(defun deep-body (forms env)
  (if (null (rest forms))
      (deep-expr (first forms) env)
      (format nil "(.seq ~A ~A)" (deep-expr (first forms) env) (deep-body (rest forms) env))))

(defun deep-cond (e env)
  (let ((op (and (consp e) (first e))))
    (cond ((assoc op *cmps*)
           (format nil "(.cmp ~A ~A ~A)" (deep-cmpop op) (deep-expr (second e) env)
                   (deep-expr (third e) env)))
          ((eq op 'not) (format nil "(.not ~A)" (deep-cond (second e) env)))
          ((eq op 'and) (format nil "(.and ~A ~A)" (deep-cond (second e) env) (deep-cond (third e) env)))
          ((eq op 'or) (format nil "(.or ~A ~A)" (deep-cond (second e) env) (deep-cond (third e) env)))
          (t (fwl-error "deep: condition ~S" e)))))

(defun deep-lets (bindings body env k)
  "LET's bindings, one at a time, then K on the body."
  (if (null bindings)
      (funcall k body env)
      (destructuring-bind (v init) (first bindings)
        (format nil "(~A ~A ~A ~A)" (if (eq k #'deep-body) ".letE" ".letS") (deep-str v)
                (deep-expr init env) (deep-lets (rest bindings) body (cons v env) k)))))

(defvar *deep-arity*)                       ; the carried values a step's NEXT gives

(defun deep-step (forms env)
  (if (null (rest forms))
      (deep-step1 (first forms) env)
      (format nil "(.seq ~A ~A)" (deep-expr (first forms) env) (deep-step (rest forms) env))))
(defun deep-step1 (f env)
  (let ((op (and (consp f) (first f))))
    (cond ((eq op 'next) (format nil "(.next ~A)" (deep-args (rest f) env)))
          ((eq op 'let) (deep-lets (second f) (cddr f) env #'deep-step))
          ((eq op 'if) (format nil "(.ite ~A ~A ~A)" (deep-cond (second f) env)
                               (deep-step1 (third f) env) (deep-step1 (fourth f) env)))
          ((eq op 'fold)
           (destructuring-bind ((v from below) carried (step-kw &rest step) &rest rest) (rest f)
             (declare (ignore step-kw))
             (let ((names (mapcar #'first carried)))
               (format nil "(.foldS ~A ~A ~A [~{~A~^, ~}] ~A ~A ~A)" (deep-str v)
                       (deep-expr from env) (deep-expr below env) (mapcar #'deep-str names)
                       (deep-args (mapcar #'second carried) env)
                       (let ((*deep-arity* (length names)))
                         (deep-step step (append (reverse names) (list v) env)))
                       (deep-step rest (append (reverse names) env))))))
          ;; a path that fails: never reaches a NEXT, so any will do
          ((eq op 'fail) (format nil "(.seq ~A (.next ~A))" (deep-expr f env)
                                 (deep-args (make-list *deep-arity* :initial-element 0) env)))
          (t (fwl-error "deep: step ends in ~S" f)))))

(defun deep-expr (e env)
  (cond
    ((integerp e) (deep-lit e))
    ((symbolp e)
     (if (member e env)
         (format nil "(.var ~A)" (deep-str e))
         (multiple-value-bind (v found) (gethash e *consts*)
           (unless found (fwl-error "deep: unbound ~A" e))
           (deep-lit v))))
    (t
     (let ((op (first e)) (args (rest e)))
       (cond
         ((assoc op *binops*)
          (format nil "(.bin ~A ~A ~A)" (deep-binop op) (deep-expr (first args) env)
                  (deep-expr (second args) env)))
         ((eq op 'let) (deep-lets (first args) (rest args) env #'deep-body))
         ((eq op 'if)
          (format nil "(.ite ~A ~A ~A)" (deep-cond (first args) env) (deep-expr (second args) env)
                  (deep-expr (third args) env)))
         ((eq op 'when)
          (format nil "(.when ~A ~A)" (deep-cond (first args) env) (deep-body (rest args) env)))
         ((eq op 'unless)
          (format nil "(.when (.not ~A) ~A)" (deep-cond (first args) env) (deep-body (rest args) env)))
         ((eq op 'for)
          (destructuring-bind ((v from below) &rest body) args
            (format nil "(.forE ~A ~A ~A ~A)" (deep-str v) (deep-expr from env) (deep-expr below env)
                    (deep-body body (cons v env)))))
         ((eq op 'fold)
          (destructuring-bind ((v from below) carried (step-kw &rest step) &rest rest) args
            (declare (ignore step-kw))
            (let ((names (mapcar #'first carried)))
              (format nil "(.foldE ~A ~A ~A [~{~A~^, ~}] ~A ~A ~A)" (deep-str v)
                      (deep-expr from env) (deep-expr below env) (mapcar #'deep-str names)
                      (deep-args (mapcar #'second carried) env)
                      (let ((*deep-arity* (length names)))
                        (deep-step step (append (reverse names) (list v) env)))
                      (deep-body rest (append (reverse names) env))))))
         ((eq op 'tref)
          (let ((tb (find-table (first args))))
            (format nil "(.tref ~A [~{0x~X~^, ~}] ~A)" (deep-str (first args)) (cdr tb)
                    (deep-expr (second args) env))))
         ((eq op 'fail) (format nil "(.fail ~D)" (first args)))
         ((find-prim op) (format nil "(.prim ~A ~A)" (deep-prim op) (deep-args args env)))
         ((find-proc op)
          (let ((r (deep-proc-ref (find-proc op))))
            (format nil "(.call ~A.name ~A.params ~A.body ~A.hv 0 ~A)" r r r r (deep-args args env))))
         (t (fwl-error "deep: ~S" e)))))))

(defun emit-deep (out module)
  (format out "-- GENERATED by snpfw/fwl.lisp from the FWL source.  Do not edit.~%")
  (let* ((*deep-prefix* (subseq module 0 (1+ (or (position #\. module :from-end t) -1))))
         (*deep-module* module)
         (mods (mapcar (lambda (u) (concatenate 'string *deep-prefix* (string-capitalize u)))
                       *imports*)))
    (format out "import Snpfw.Fwl.Link~%~{import ~A~%~}~%namespace ~A~%open Snpfw.Fwl~%~%"
            mods module)
    (let ((own (remove-if #'proc-from *procs*)))
      (dolist (p own)
        (format out "def ~A : Proc where~%  name := \"~A\"~%  params := [~{~A~^, ~}]~%  hv := ~A~%  body :=~%    ~A~%~%"
                (lean-name (proc-name p)) (asm-name (proc-name p))
                (mapcar #'deep-str (proc-params p))
                (if (eq (proc-ret p) :u64) "true" "false")
                (deep-body (proc-body p) (proc-params p))))
      (format out "/-- This unit's procedures, in order. -/~%def procs : List Proc := [~{~A~^, ~}]~%~%"
              (mapcar (lambda (p) (lean-name (proc-name p))) own)))
    (format out "end ~A~%" module)))

;;; ------------------------------------------------------------------ driver
(defun main (args)
  (destructuring-bind (mode src &rest rest) args
    (load-unit src)
    (cond
      ((string= mode "lean")
       (destructuring-bind (module out) rest
         (with-open-file (o out :direction :output :if-exists :supersede)
           (emit-lean o module))))
      ((string= mode "deep")
       (destructuring-bind (module out) rest
         (with-open-file (o out :direction :output :if-exists :supersede)
           (emit-deep o module))))
      (t (fwl-error "mode ~A" mode)))))

(let ((args (rest sb-ext:*posix-argv*)))
  (when args
    (handler-case (main args)
      (error (c) (format *error-output* "~A~%" c) (sb-ext:exit :code 1)))))
