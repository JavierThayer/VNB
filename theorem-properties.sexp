;;; theorem-properties.sexp -- hand-kept PROPERTIES of theorem names (USER 12-11).
;;;
;;; DATA ONLY.  Nothing reads this file yet: no loader exists, and no gate checks it.
;;;
;;; Entries are written by hand, by the user or by Claude.  Claude's entries carry (by claude).
;;; Editing this file re-proves nothing: it is in no certificate key.
;;;
;;; One entry per theorem name:
;;;   (theorem NAME
;;;     (type STRING)                   ; one of "theorem" "proposition" "lemma" "corollary" "observation"
;;;     (alternate-names STRING ...)    ; what the result is called
;;;     (lookup-keys STRING ...)        ; what a search for it would use
;;;     [(by claude)])                  ; present only on entries Claude wrote
;;;
;;; Example (not an entry):
;;;   (theorem weierstrass-factorization
;;;     (type "theorem")
;;;     (alternate-names "Weierstrass Factorization Theorem" "Weierstrass product theorem")
;;;     (lookup-keys "entire function" "infinite product" "zeros"))
;;;
;;; Planned checks, once a loader exists:
;;;   - a NAME that is not an installed theorem warns (stale);
;;;   - a type outside the list is an error;
;;;   - an unknown field warns.
;;;   - scratchpad/rename-sym.py must also rewrite this file.
