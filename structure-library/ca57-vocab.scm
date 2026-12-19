;;; ca57-vocab.scm -- complex-analysis 5.10-5.14 (Ascoli-Arzela on a separable locally compact
;;; metric space X, functions X -> C): vocabulary.  Agent CA-5-7, 2026-10-30.
;;; Destination: structure-library/.  Library: complex-analysis.  No proof in this file.
;;; Load window: after the metric-space vocabulary (IS-CONTINUOUS, SUBSPACE-MS, IS-COMPACT, SUBSEQ,
;;; STRICTLY-MONO-NN) and cc-ms; nothing else.
;;;
;;; MS-CC-CONT-FNS(X)                 C(X) of the notes (5.1): the continuous complex-valued functions
;;;                                   on the metric space X.
;;; MS-UNIF-ON-COMPACTA(X, T, f, g)   the sequence f_k : X -> T converges to g uniformly on every
;;;                                   compact subset of X (the topology of C(X), 5.1; for X an open
;;;                                   subset of C and T = C this is UNIF-ON-COMPACTA).
;;; IS-REL-COMPACT-CX(X, E)           E is relatively compact in C(X) for the topology of uniform
;;;                                   convergence on compact sets, read SEQUENTIALLY: every sequence of
;;;                                   E has a subsequence converging uniformly on compact sets to a
;;;                                   member of C(X).  For X separable and locally compact C(X) is
;;;                                   metrizable (5.2), and in a metric space relative compactness is
;;;                                   this sequential property; the same reading as 5.7 (the user's
;;;                                   decision of 2026-10-14).
(def-functoid 'MS-CC-CONT-FNS '(mcs_)
  '(SEP mcf_ (FUN (PTS mcs_) CC) (IS-CONTINUOUS mcs_ CC-MS mcf_)))
(notation! 'MS-CC-CONT-FNS 'kind 'functoid 'arity 1 'english "C($1), the continuous complex functions on $1")
(def-predicate 'MS-UNIF-ON-COMPACTA '(mus_ mut_ muf_ mug_)
  '(FORALL muq_ (IMPLIES (SUBSET muq_ (PTS mus_)) (IMPLIES (IS-COMPACT (SUBSPACE-MS mus_ muq_))
     (FORALL mue_ (IMPLIES (POS-RR mue_) (FORSOME mun_ (AND (IN mun_ NN)
       (FORALL muk_ (IMPLIES (IN muk_ NN) (IMPLIES (<= mun_ muk_)
         (FORALL muy_ (IMPLIES (IN muy_ muq_)
           (<= ((DIST mut_) ((muf_ muk_) muy_) (mug_ muy_)) mue_))))))))))))))
(notation! 'MS-UNIF-ON-COMPACTA 'kind 'predicate 'arity 4
           'english "$3 converges to $4 uniformly on the compact subsets of $1 (values in $2)")
(def-predicate 'IS-REL-COMPACT-CX '(mrs_ mre_)
  '(FORALL mrq_ (IMPLIES (IN mrq_ (FUN NN mre_))
     (FORSOME mrp_ (AND (STRICTLY-MONO-NN mrp_)
       (FORSOME mrg_ (AND (IN mrg_ (MS-CC-CONT-FNS mrs_))
         (MS-UNIF-ON-COMPACTA mrs_ CC-MS (SUBSEQ mrq_ mrp_) mrg_))))))))
(notation! 'IS-REL-COMPACT-CX 'kind 'predicate 'arity 2
           'english "$2 is relatively compact in C($1) (uniform convergence on compact sets)")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'MS-CC-CONT-FNS 'tex "\\mathbf{C}({$1})")
(notation! 'MS-UNIF-ON-COMPACTA 'tex "{$3} \\to {$4} \\text{ uniformly on the compact subsets of } {$1}")
(notation! 'IS-REL-COMPACT-CX 'tex "{$2} \\text{ is relatively compact in } \\mathbf{C}({$1})")
