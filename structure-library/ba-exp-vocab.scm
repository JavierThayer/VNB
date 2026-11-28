;;; bxp-vocab.scm -- BANACH ALGEBRAS: finite sums of algebra elements, the Cauchy product terms, and the
;;; exponential EL-EXP(a, x) = sum_k x^k / k!.  F. J. Thayer, "Banach Algebras and Applications", ch. 1
;;; (the series of 1.33, and the exponential used by Fuglede's theorem for 1.67-1.68).
;;; DEFINITIONS ONLY.  Agent BA-1126-F, 2026-11-26.  Destination: structure-library/ba-exp-vocab.scm.
;;; Library: operator-algebras.  Load window: after structure-library/ba-vocab.scm (EL-POW, BA-METRIC-SPACE)
;;; and structure-library/power-series.scm (SERIES-PARTIAL-SUM); placed after ba-spec17.
;;; Binders bx*_ (bxa_ bxf_ bxg_ bxk_ bxv_ bxx_ bxj_ bxi_ bxn_ bxl_), used by no other file.
;;;
;;;   BA-PSUM(a, f, n)          sum_(k < n) f(k) in the algebra a
;;;   CAUCHY-TERM(a, f, g, n)   sum_(i <= n) f(i) g(n - i)       (the n-th term of the Cauchy product)
;;;   SERIES-CAUCHY-TERM(f, g, n)   the same over RR
;;;   EXP-TERM(a, x)            the sequence k |-> (1/k!) x^k
;;;   EL-EXP(a, x)              the limit of the partial sums of EXP-TERM(a, x)

(def-by-nn-recursion 'BA-PSUM '(bxa_ bxf_)
  '(VZERO bxa_)
  '(bxk_ bxv_)
  '((VADD bxa_) bxv_ (bxf_ bxk_)))

(def-functoid 'CAUCHY-TERM '(bxa_ bxf_ bxg_ bxn_)
  '(BA-PSUM bxa_ (VNB-LAMBDA bxi_ NN ((VMUL bxa_) (bxf_ bxi_) (bxg_ (NN-MINUS bxn_ bxi_)))) (succ bxn_)))

(def-functoid 'SERIES-CAUCHY-TERM '(bxf_ bxg_ bxn_)
  '(SERIES-PARTIAL-SUM (VNB-LAMBDA bxi_ NN (* (bxf_ bxi_) (bxg_ (NN-MINUS bxn_ bxi_)))) (succ bxn_)))

(def-functoid 'EXP-TERM '(bxa_ bxx_)
  '(VNB-LAMBDA bxj_ NN ((ACT bxa_) (recip (factorial bxj_)) (EL-POW bxa_ bxx_ bxj_))))

(def-functoid 'EL-EXP '(bxa_ bxx_)
  '(IOTA bxl_ (CONVERGES-TO (BA-METRIC-SPACE bxa_) (VNB-LAMBDA bxn_ NN (BA-PSUM bxa_ (EXP-TERM bxa_ bxx_) bxn_)) bxl_)))

(notation! 'BA-PSUM 'kind 'functoid 'arity 3 'english "the sum of $2(k) over k below $3 in $1"
           'tex "\\sum_{k < $3} {$2}(k)")
(notation! 'CAUCHY-TERM 'kind 'functoid 'arity 4 'english "the $4-th Cauchy product term of $2 and $3 in $1"
           'tex "\\sum_{i \\le $4} {$2}(i)\\,{$3}($4 - i)")
(notation! 'SERIES-CAUCHY-TERM 'kind 'functoid 'arity 3 'english "the $3-th Cauchy product term of the real sequences $1 and $2"
           'tex "\\sum_{i \\le $3} {$1}(i)\\,{$2}($3 - i)")
(notation! 'EXP-TERM 'kind 'functoid 'arity 2 'english "the sequence k |-> $2^k / k! in $1"
           'tex "\\left(\\frac{{$2}^k}{k!}\\right)_k")
(notation! 'EL-EXP 'kind 'functoid 'arity 2 'english "the exponential of $2 in $1"
           'tex "\\exp({$2})")
