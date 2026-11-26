;;; ba-deficiency-vocab.scm -- THE DEFICIENCY SPACES of a graph (th-main 5.18) and the graph pieces of
;;; von Neumann's decomposition (th-main 5.19 (b)), in the graph form of BanachAlgebras.pdf ch. 3.
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Agent CAY-1125-B, wave 2026-11-25.  Destination: structure-library/ba-deficiency-vocab.scm.
;;; Library: operator-algebras.
;;; Load window: after structure-library/ba-unbdd-vocab (graphs) and hilbert-space (PERP); named in no
;;; proof here.
;;;
;;; An operator is its GRAPH, a subset of H x H = CARTESIAN(VEC v, VEC v) (decision D4); a pair
;;; (eta, psi) of the notes is the literal list [eta, psi].
;;;
;;;   ran(G + l)  = { psi + l eta : (eta, psi) in G }                     GRAPH-RAN-SHIFT(v, G, l)
;;;   N+(G)       = ran(G + i)^perp       (th-main (5.8))                 DEFICIENCY-SPACE-PLUS(v, G)
;;;   N-(G)       = ran(G - i)^perp       (th-main (5.9))                 DEFICIENCY-SPACE-MINUS(v, G)
;;;   {(phi, l phi) : phi in S}, the graph of l I restricted to S         SCALAR-GRAPH(v, S, l)
;;;
;;; The perp is the tree's PERP(v, -) (z in PERP(v, K) iff <z | k> = 0 for every k in K).
;;; Binders zd*_ (zdy_ zda_ zdb_ zdp_), parameters zdv_ (the space), zdg_ (a graph), zdl_ (a scalar),
;;; zds_ (a subset of H); used by no other file.

(def-functoid 'GRAPH-RAN-SHIFT '(zdv_ zdg_ zdl_)
  '(SEP zdy_ (VEC zdv_)
     (FORSOME zda_ (AND (IN zda_ (VEC zdv_))
       (FORSOME zdb_ (AND (IN zdb_ (VEC zdv_))
         (AND (IN (LIST zda_ zdb_) zdg_)
              (= zdy_ ((VADD zdv_) zdb_ ((ACT zdv_) zdl_ zda_))))))))))

(def-functoid 'DEFICIENCY-SPACE-PLUS '(zdv_ zdg_)
  '(PERP zdv_ (GRAPH-RAN-SHIFT zdv_ zdg_ +i)))

(def-functoid 'DEFICIENCY-SPACE-MINUS '(zdv_ zdg_)
  '(PERP zdv_ (GRAPH-RAN-SHIFT zdv_ zdg_ (- +i))))

(def-functoid 'SCALAR-GRAPH '(zdv_ zds_ zdl_)
  '(SEP zdp_ (CARTESIAN (VEC zdv_) (VEC zdv_))
     (AND (IN (NTH 1 zdp_) zds_)
          (= (NTH 2 zdp_) ((ACT zdv_) zdl_ (NTH 1 zdp_))))))

(notation! 'GRAPH-RAN-SHIFT 'kind 'functoid 'arity 3 'english "the range of the graph $2 plus $3" 'tex "\\mathrm{ran}\\,({$2} + {$3})")
(notation! 'DEFICIENCY-SPACE-PLUS 'kind 'functoid 'arity 2 'english "the deficiency space N+ of the graph $2" 'tex "N_{+}({$2})")
(notation! 'DEFICIENCY-SPACE-MINUS 'kind 'functoid 'arity 2 'english "the deficiency space N- of the graph $2" 'tex "N_{-}({$2})")
(notation! 'SCALAR-GRAPH 'kind 'functoid 'arity 3 'english "the graph of $3 times the identity on $2" 'tex "\\Gamma_{{$3}}({$2})")
