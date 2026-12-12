;;; modules.scm -- THE MODULES of the VNB tree: a catalog (USER 12-06, 12-11).
;;;
;;; DATA ONLY.  Nothing loads or reads this file yet: load.scm does not name it, and no gate checks it.
;;;
;;; A module is a set of libraries (libraries.sexp) that is loaded as one unit.  Every module includes BASE, which
;;; holds what any mathematician working in analysis or algebra is expected to know.  An add-on module adds
;;; libraries on top of BASE.
;;;
;;; The membership below follows the library imports.  Each add-on library imports only core, and no BASE library
;;; imports an add-on, so BASE is closed under the library gate.
;;;
;;; Entry: (NAME (title STRING) (about STRING) (imports MODULE ...) (libraries LIBRARY ...) (status SYMBOL)).
;;; BASE is implied in every add-on's imports.
;;;
;;; Status:
;;;   identified -- named by the user (12-11; kernel-encoded a separate module, 12-11).
;;;
;;; Exam rule (USER 12-11): for now EVERY module is in the nightly exam, wherever it lives.  The kernel encoded stays
;;; in the exam always (USER 12-06).

(define *vnb-modules*
  '((base
     (title "Base")
     (about "Foundations, algebra, linear algebra, analysis, complex analysis, measure, operator algebras and compact groups: the working mathematics of an analyst or algebraist.")
     (imports)
     (libraries core algebra linear-algebra analysis complex-analysis measure operator-algebras compact-groups)
     (status identified))
    (network-security
     (title "Models of Network Security")
     (about "Strand spaces: messages, strands, bundles, origination, the adversary; protocol correctness (Needham-Schroeder-Lowe).")
     (imports base)
     (libraries strand)
     (status identified))
    (geometry
     (title "Geometry")
     (about "Ordered geometry on a betweenness relation; collinearity, lines as maximal collinear sets; the Sylvester-Gallai theorem.")
     (imports base)
     (libraries geometry)
     (status identified))
    (kernel-encoded
     (title "The Kernel Encoded")
     (about "VNB's expressions and core calculus encoded as sets; the kernel's rules as admissible rules of the core.")
     (imports base)
     (libraries meta)
     (status identified))))
