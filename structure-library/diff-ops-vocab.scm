;;; diff-ops-vocab.scm -- DIFFERENTIAL OPERATORS OF ORDER AT MOST k (th-main 6.7, 6.8 (2), 6.9).  DEFINITIONS ONLY (PARTIAL-B39, 2026-12-14).
;;;   DIFF-OPS(n, u, k)   the maps p of C_0^infty(u) into itself with p phi = sum_{|al| <= k} a_al d^al phi for a family of smooth
;;;                       coefficients a_al.  For k < 0 the sum is empty: the zero operator only.
;;; Load window: after do1-vocab.
(def-functoid 'DIFF-OPS '(n u k)
  '(SEP dopp_ (FUN (TEST-FNS n u) (TEST-FNS n u))
     (FORSOME dopc_ (AND (IS-DIFF-COEFFS n u k dopc_)
       (FORALL dopf_ (IMPLIES (IN dopf_ (TEST-FNS n u))
         (FORALL dopy_ (IMPLIES (IN dopy_ u)
           (= ((dopp_ dopf_) dopy_) ((DIFF-OP-APPLY n u k dopc_ dopf_) dopy_))))))))))
(notation! 'DIFF-OPS 'kind 'functoid 'arity 3
           'english "the differential operators of order at most $3 on the test functions on the open set $2 of R^$1")
