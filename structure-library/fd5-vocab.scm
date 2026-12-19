;;; fd5-vocab.scm -- THE TEST FUNCTIONS OF AN OPEN SET OF R^n, EXTENDED BY ZERO TO R^n.  DEFINITION ONLY.
;;; Agent FT-DENSE5, wave FT3 (2026-12-07).  New definition, the user's to confirm.
;;; DESTINATION: structure-library/fd5-vocab.scm.  Library: operator-algebras (beside gf1-vocab, whose ZERO-EXTEND
;;; it uses).  Load window: after structure-library/fpt-vocab (TEST-FNS) and structure-library/gf1-vocab
;;; (ZERO-EXTEND); before theorem-library/fd5-dense.
;;;
;;;   TEST-FNS-RN(n, om)   C_0^infty(om) seen inside the functions on R^n: the g in FUN(R^n, CC) equal to
;;;                        ZERO-EXTEND(om, R^n, p) for some p in TEST-FNS(n, om).  This is the class the density
;;;                        theorems approximate with, since L^1(om) and L^2(om) are taken (as in FT-DENSE2) as the
;;;                        functions on R^n that vanish off om.
;;;
;;; BINDERS: fd5g_ fd5p_, bound nowhere else in the tree.

(def-functoid 'TEST-FNS-RN '(n om)
  '(SEP fd5g_ (FUN (FUN (INTERVAL 1 n) RR) CC)
     (FORSOME fd5p_ (AND (IN fd5p_ (TEST-FNS n om))
                         (= fd5g_ (ZERO-EXTEND om (FUN (INTERVAL 1 n) RR) fd5p_))))))
(notation! 'TEST-FNS-RN 'kind 'functoid 'arity 2
           'english "the test functions on the open set $2 of R^$1, extended by zero to R^$1"
           'noun "C_0^infty($2)"
           'tex "\\widetilde{\\mathbf{C}}_{c}^{\\infty}($2)")   ; FNSPACE-2: TEST-FNS's letter, the tilde of extension by zero
