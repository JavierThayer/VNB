;;; ba-abs-graph-vocab.scm -- B29 (2026-12-14): |T| FOR A CLOSED OPERATOR T (Definition 3.25) of
;;; F. J. Thayer, "Banach Algebras and Applications" (docs/BanachAlgebras.pdf), chapter 3.
;;; DEFINITIONS ONLY.  DESTINATION: structure-library/ba-abs-graph-vocab.scm.  Load window: after structure-library/ba-unbdd-vocab.
;;;   IS-POSITIVE-GRAPH(v, G)  <x | y> is real and >= 0 for every (x, y) in the graph G, that is <x | T x> >= 0 on dom T.
;;;   ABS-GRAPH(v, G)          THE self-adjoint positive graph S with S o S = G* o G (an IOTA): |T| = sqrt(T* T) for T with the
;;;                            graph G.  abs-graph-spec and abs-graph-unique (theorem-library/partial-b29-abs-graph.scm) prove that
;;;                            for T closed, linear and densely defined there is exactly one such S.
;;; Binders abgx_ abgy_ abgs_, parameters abgv_ abgg_.

(def-predicate 'IS-POSITIVE-GRAPH '(abgv_ abgg_)
  '(FORALL abgx_ (IMPLIES (IN abgx_ (VEC abgv_)) (FORALL abgy_ (IMPLIES (IN abgy_ (VEC abgv_))
     (IMPLIES (IN (LIST abgx_ abgy_) abgg_)
       (AND (IN ((IP abgv_) abgx_ abgy_) RR) (<= 0 ((IP abgv_) abgx_ abgy_)))))))))

(def-functoid 'ABS-GRAPH '(abgv_ abgg_)
  '(IOTA abgs_ (AND (IS-SELF-ADJOINT-GRAPH abgv_ abgs_)
               (AND (IS-POSITIVE-GRAPH abgv_ abgs_)
                    (= (GRAPH-COMPOSE abgv_ abgs_ abgs_) (GRAPH-COMPOSE abgv_ (GRAPH-ADJOINT abgv_ abgg_) abgg_))))))

(notation! 'IS-POSITIVE-GRAPH 'kind 'predicate 'arity 2 'english "$2 is a positive graph in $1 x $1")
(notation! 'ABS-GRAPH 'kind 'functoid 'arity 2 'english "the absolute value of the closed operator $2" 'tex "\\left|{$2}\\right|")
