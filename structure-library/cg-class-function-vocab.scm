;;; cg-class-function-vocab.scm -- THE CLASS FUNCTIONS in L^2 of a compact metric group.
;;; Bundle B30, 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-class-function-vocab.scm.  Library: compact-groups.
;;; Load window: after uconj-vocab (CL2D-COMP-OP) and cl2-direct-vocab (HAAR-L2D).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", section 4.1, formula (58).
;;;
;;;   L2-CLASS-FUNCTIONS(g)  the u in HAAR-L2D(g) with I(a) u = u for every a in g, where [I(a) f](x) = f(a^-1 x a) on classes

(def-functoid 'L2-CLASS-FUNCTIONS '(cgkg_)
  '(SEP cgku_ (VEC (HAAR-L2D cgkg_))
     (FORALL cgka_ (IMPLIES (IN cgka_ (PTS (METRIC-GROUP-MS cgkg_)))
       (= ((CL2D-COMP-OP (PTS (METRIC-GROUP-MS cgkg_)) (BOREL-SETS (METRIC-GROUP-MS cgkg_)) (HAAR-MEASURE cgkg_)
             (VNB-LAMBDA cgkx_ (PTS (METRIC-GROUP-MS cgkg_)) ((OPR cgkg_) ((OPR cgkg_) ((INV cgkg_) cgka_) cgkx_) cgka_)))
           cgku_)
          cgku_)))))

(notation! 'L2-CLASS-FUNCTIONS 'kind 'functoid 'arity 1 'english "the class functions in L^2($1)" 'tex "\\mathbf{L}^{2}_{\\mathrm{Class}}($1)")
