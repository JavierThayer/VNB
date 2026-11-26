;;; ba-cayley-inv-vocab.scm -- agent CAY-1125-A, wave 2026-11-25.  Library: operator-algebras.
;;; Destination: structure-library/ba-cayley-inv-vocab.scm.  DEFINITIONS ONLY: no proof, no support.
;;; Load window: after structure-library/ba-unbdd-vocab (IS-LINEAR-GRAPH, GRAPH-DOM, IS-SYMMETRIC-GRAPH,
;;; IS-ISOMETRIC-GRAPH, IS-FUNCTIONAL-GRAPH) and calc3-vocab (IS-DENSE).
;;;
;;; Sources: F. J. Thayer, "Banach Algebras and Applications" (docs/BanachAlgebras.pdf) ch. 3, eq. (61);
;;; the Operadores book (docs/th-main.pdf) section 5.2.1, Def 5.12, 5.13, Prop 5.15-5.17.
;;; Graph form (decision D4): an operator is its graph, a subset of H x H = CARTESIAN(VEC v, VEC v).
;;;
;;; THE INVERSE CAYLEY TRANSFORM (BA eq. (61), the factor 1/2 dropped as the notes do):
;;;   Cinv(U) = { (-i (eta - phi), eta + phi) : (eta, phi) in U }.
;;; The book's Def 5.13 maps (I - W) phi |-> i (I + W) phi; its graph is i * (the notes' pair with
;;; eta := phi, phi := W phi) up to the scalar i on the first slot, the same set for a linear W.
;;; ran(G + k) (the book's ran(T + k)) is NOT defined here: it is CAY-1125-B's GRAPH-RAN-SHIFT
;;;   (structure-library/ba-deficiency-vocab.scm), { psi + k eta : (eta, psi) in G }, which the proofs
;;;   of dom C(G) = ran(G + i) and ran C(G) = ran(G - i) use.
;;; RAN(I - U) (the book's ran(I - W)): { eta - phi : (eta, phi) in U }.
;;; The two classes of Prop 5.16 (1):
;;;   IS-DD-SYMMETRIC-GRAPH: a densely defined symmetric (linear) operator;
;;;   IS-CAYLEY-ISOMETRY-GRAPH: a linear isometry U : dom U -> H with ran(I - U) dense.
;;; Binders ci*_ (cip_ ciq_ cix_), used by no other file.  Parameters civ_ (the space), cig_ (a graph),
;;; cik_ (a scalar).

(def-functoid 'CAYLEY-INV-GRAPH '(civ_ cig_)
  '(SEP cip_ (CARTESIAN (VEC civ_) (VEC civ_))
     (FORSOME ciq_ (AND (IN ciq_ cig_)
       (= cip_ (LIST ((ACT civ_) (- +i) ((VADD civ_) (NTH 1 ciq_) ((VNEG civ_) (NTH 2 ciq_))))
                     ((VADD civ_) (NTH 1 ciq_) (NTH 2 ciq_))))))))

(def-functoid 'GRAPH-DIFF-RAN '(civ_ cig_)
  '(SEP cix_ (VEC civ_)
     (FORSOME ciq_ (AND (IN ciq_ cig_)
       (= cix_ ((VADD civ_) (NTH 1 ciq_) ((VNEG civ_) (NTH 2 ciq_))))))))

(def-predicate 'IS-DD-SYMMETRIC-GRAPH '(civ_ cig_)
  '(AND (IS-LINEAR-GRAPH civ_ cig_)
   (AND (IS-FUNCTIONAL-GRAPH civ_ cig_)
   (AND (IS-SYMMETRIC-GRAPH civ_ cig_)
        (IS-DENSE (IP-METRIC-SPACE civ_) (GRAPH-DOM civ_ cig_))))))

(def-predicate 'IS-CAYLEY-ISOMETRY-GRAPH '(civ_ cig_)
  '(AND (IS-LINEAR-GRAPH civ_ cig_)
   (AND (IS-FUNCTIONAL-GRAPH civ_ cig_)
   (AND (IS-ISOMETRIC-GRAPH civ_ cig_)
        (IS-DENSE (IP-METRIC-SPACE civ_) (GRAPH-DIFF-RAN civ_ cig_))))))

(notation! 'CAYLEY-INV-GRAPH 'kind 'functoid 'arity 2 'english "the inverse Cayley transform of $2" 'tex "C^{-1}({$2})")
(notation! 'GRAPH-DIFF-RAN 'kind 'functoid 'arity 2 'english "the range of I minus the graph $2" 'tex "\\mathrm{ran}\\,(I - {$2})")
(notation! 'IS-DD-SYMMETRIC-GRAPH 'kind 'predicate 'arity 2 'english "$2 is a densely defined symmetric operator")
(notation! 'IS-CAYLEY-ISOMETRY-GRAPH 'kind 'predicate 'arity 2 'english "$2 is a linear isometry with ran(I - $2) dense")
