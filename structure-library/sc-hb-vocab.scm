;;; HILBERT-SEMINORMS(v): a complex inner-product space as a one-seminorm Frechet structure over CC: the constant
;;; NN-indexed family k |-> ||.||.
(def-functoid 'HILBERT-SEMINORMS '(v)
  '(VNB-LAMBDA shbk_ NN (CIPS-VNRM v)))
(def-comments! 'HILBERT-SEMINORMS
  "$v$ is a complex inner-product space; the family is constant: every member is the norm $x \\mapsto \\lVert x \\rVert$ of $v$.")
(notation! 'HILBERT-SEMINORMS 'kind 'functoid 'arity 1
           'english "the one-seminorm family of $1")
;;; IS-CONT-EMBED(v1, v, j): th-main Obs 8.1 -- "H1 subset H": the Hilbert space v1 is embedded in the Hilbert space v
;;; linearly and continuously (not necessarily isometrically) by the bounded injective operator j.
(def-predicate 'IS-CONT-EMBED '(v1 v j)
  '(AND (IS-HILBERT-SPACE v1)
     (AND (IS-HILBERT-SPACE v)
       (AND (IN j (BOUNDED-OPS v1 v))
         (FORALL ceax_ (IMPLIES (IN ceax_ (VEC v1)) (FORALL ceay_ (IMPLIES (IN ceay_ (VEC v1))
           (IMPLIES (= (j ceax_) (j ceay_)) (= ceax_ ceay_))))))))))
(notation! 'IS-CONT-EMBED 'kind 'predicate 'arity 3
           'english "$3 embeds $1 continuously in $2")
(def-comments! 'IS-CONT-EMBED
  "$v_1$ and $v$ are Hilbert spaces and $j$ a bounded injective linear operator from $v_1$ to $v$: the meaning of $H_1 \\subseteq H$ in th-main Obs.~8.1.")
;;; SN-CONV(m, ix, pf, seq, lim): th-main s. 8.4 -- the sequence seq converges to lim for the family of seminorms
;;; {pf(i) : i in ix} (any index set): pf(i)(seq(j) - lim) -> 0 for every i.  The ix-indexed twin of FR-CONV.
(def-predicate 'SN-CONV '(m ix pf seq lim)
  (forall-guarded 'sni_ '(IN sni_ ix)
    (forall-guarded 'eps '(POS-RR eps)
      (forsome-guarded 'cap '(IN cap NN)
        (forall-guarded 'j '(AND (IN j NN) (<= cap j))
          '(< ((pf sni_) ((VADD m) (seq j) ((VNEG m) lim))) eps))))))
(notation! 'SN-CONV 'kind 'predicate 'arity 5
           'english "$4 converges to $5 for the seminorms $3 over $2 on $1")
(def-comments! 'SN-CONV
  "$m$ is a module, $\\mathit{pf}(i)$ for $i \\in \\mathit{ix}$ its seminorms (any index set), $\\mathit{seq}$ a sequence of vectors and $\\mathit{lim}$ the limit.")
;;; ANTIDUAL(v): th-main s. 2.4 / 8.1 -- the continuous conjugate-linear functionals on the complex inner-product
;;; space v, as a module of functions (pointwise operations) with the dual inner product transported along the
;;; Riesz map.  RIESZ-ANTI(v): a |-> (x |-> <a | x>), linear (the tree's ip is linear in its FIRST slot).
(def-functoid 'ANTIDUAL-VEC '(v)
  '(SEP adf_ (FUN (VEC v) CC)
     (AND (FORALL adx_ (IMPLIES (IN adx_ (VEC v)) (FORALL ady_ (IMPLIES (IN ady_ (VEC v))
            (= (adf_ ((VADD v) adx_ ady_)) (+ (adf_ adx_) (adf_ ady_)))))))
       (AND (FORALL adc_ (IMPLIES (IN adc_ CC) (FORALL adx_ (IMPLIES (IN adx_ (VEC v))
              (= (adf_ ((ACT v) adc_ adx_)) (* (conjugate adc_) (adf_ adx_)))))))
            (IS-CONTINUOUS (IP-METRIC-SPACE v) CC-MS adf_)))))
(def-comments! 'ANTIDUAL-VEC
  "the functions $f$ from the vectors of $v$ to $\\mathbb{C}$ with $f(x+y) = f(x) + f(y)$, $f(c x) = \\bar{c} f(x)$, continuous for the norm of $v$.")
(notation! 'ANTIDUAL-VEC 'kind 'functoid 'arity 1
           'english "the continuous conjugate-linear functionals on $1")
(def-functoid 'RIESZ-ANTI '(v)
  '(VNB-LAMBDA rza_ (VEC v) (VNB-LAMBDA rzx_ (VEC v) ((IP v) rza_ rzx_))))
(def-comments! 'RIESZ-ANTI
  "the Riesz map of $v$: the vector $a$ goes to the functional $x \\mapsto \\langle a \\mid x \\rangle$.")
(notation! 'RIESZ-ANTI 'kind 'functoid 'arity 1
           'english "the Riesz map of $1 onto its antidual")
(def-functoid 'RIESZ-ANTI-INV '(v)
  '(VNB-LAMBDA rzf_ (ANTIDUAL-VEC v)
     (CHOICE (SEP rzb_ (VEC v) (FORALL rzx_ (IMPLIES (IN rzx_ (VEC v)) (= (rzf_ rzx_) ((IP v) rzb_ rzx_))))))))
(def-comments! 'RIESZ-ANTI-INV
  "the inverse of the Riesz map: a functional $f$ of the antidual goes to the vector $a$ with $f(x) = \\langle a \\mid x \\rangle$ for all $x$.")
(notation! 'RIESZ-ANTI-INV 'kind 'functoid 'arity 1
           'english "the inverse Riesz map of $1")
(def-functoid 'ANTIDUAL-MODULE '(v)
  '(CC-FN-MODULE (VEC v) (ANTIDUAL-VEC v)))
(notation! 'ANTIDUAL-MODULE 'kind 'functoid 'arity 1
           'english "the module of continuous conjugate-linear functionals on $1")
(def-functoid 'ANTIDUAL-IP '(v)
  '(VNB-LAMBDA (LIST adf_ adg_) (CARTESIAN (ANTIDUAL-VEC v) (ANTIDUAL-VEC v))
     ((IP v) ((RIESZ-ANTI-INV v) adf_) ((RIESZ-ANTI-INV v) adg_))))
(def-comments! 'ANTIDUAL-IP
  "the inner product of the antidual: $\\langle f \\mid g \\rangle = \\langle a \\mid b \\rangle$ where $a$, $b$ represent $f$, $g$.")
(notation! 'ANTIDUAL-IP 'kind 'functoid 'arity 1
           'english "the inner product of the antidual of $1")
(def-functoid 'ANTIDUAL '(v)
  '(MODULE-WITH-FORM (ANTIDUAL-MODULE v) (ANTIDUAL-IP v)))
(def-comments! 'ANTIDUAL
  "the antidual of $v$ (th-main $H^{-s}$ for $s = 0$ data): continuous conjugate-linear functionals, pointwise operations, the dual inner product.")
(notation! 'ANTIDUAL 'kind 'functoid 'arity 1
           'english "the antidual Hilbert space of $1")
;;; th-main Ex 8.27(ii): the weak topology of a Hilbert space is the seminorm topology of p_eta(xi) = |<xi | eta>|.
(def-functoid 'HILBERT-WEAK-SEMINORMS '(v)
  '(VNB-LAMBDA hwe_ (VEC v) (VNB-LAMBDA hwx_ (VEC v) (magnitude ((IP v) hwx_ hwe_)))))
(def-comments! 'HILBERT-WEAK-SEMINORMS
  "the family indexed by the vectors $\\eta$ of $v$: $p_\\eta(\\xi) = \\lvert \\langle \\xi \\mid \\eta \\rangle \\rvert$.")
(notation! 'HILBERT-WEAK-SEMINORMS 'kind 'functoid 'arity 1
           'english "the weak seminorms of $1")
(def-functoid 'HILBERT-WEAK-TOP '(v)
  '(SEMINORM-TOP (COMPLEX-INNER-PRODUCT-SPACE-AS-MODULE v) (VEC v) (HILBERT-WEAK-SEMINORMS v)))
(def-comments! 'HILBERT-WEAK-TOP
  "the weak topology of $v$: the topology defined by the seminorms $p_\\eta(\\xi) = \\lvert \\langle \\xi \\mid \\eta \\rangle \\rvert$, $\\eta$ in $v$.")
(notation! 'HILBERT-WEAK-TOP 'kind 'functoid 'arity 1
           'english "the weak topology of $1")
