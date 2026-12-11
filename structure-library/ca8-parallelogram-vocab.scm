;;; ca8-parallelogram-vocab.scm -- THE QUADRILATERAL ROAD AND THE FUNDAMENTAL PARALLELOGRAM (complex-analysis 8.6).
;;; DEFINITIONS ONLY; the laws are proven in theorem-library/ca8-parallelogram.scm and ca8-theta-zero.scm.
;;; Agent CA-8C, 2026-11-07.  Library: complex-analysis.
;;;
;;;     QUAD-ROAD(a, b, c, d)         the closed road on [0, 4] through a, b, c, d and back to a: the segment
;;;     QUAD-ROAD-DERIV(a, b, c, d)   <a, b> on [0, 1], <b, c> shifted to [1, 2], <c, d> to [2, 3], <d, a> to
;;;                                   [3, 4]; left-nested juxtapositions, exactly as TRI-ROAD (road-juxtaposition.scm),
;;;                                   with the same binder trs_ so that the shift lemmas match literally.
;;;     QUAD-INT(f, a, b, c, d)       SEG-INT(f, a, b) + SEG-INT(f, b, c) + SEG-INT(f, c, d) + SEG-INT(f, d, a),
;;;                                   the integral around the quadrilateral, as TRI-INT.
;;;     THETA-PARALLELOGRAM(tau, a)    the book's fundamental parallelogram P_Omega of the theta lattice
;;;                                   Omega = rho ZZ + i rho tau ZZ based at a (p. 136): the z in CC with
;;;                                   0 <= R(z - a) < rho and 0 <= I(z - a) < rho, R = LATTICE-R(tau, .),
;;;                                   I = LATTICE-I(tau, .) the real coordinates of (241), z = R(z) + i I(z) tau.
;;;                                   The book's {a + t1 rho + t2 i rho tau : 0 <= t1, t2 < 1} is this set (t1 rho =
;;;                                   R(z - a), t2 rho = I(z - a), lattice-ri-unique).
;;; REJECTED ALTERNATIVE for THETA-PARALLELOGRAM: the existential form {a + t1 rho + t2 i rho tau}; every consumer
;;; needs the coordinates of a given point, and LATTICE-R / LATTICE-I give them without a witness.
;;; BINDERS: qra_ qrb_ qrc_ qrd_ (parameters), trs_ (the shifted sides, as TRI-ROAD), qif_ (QUAD-INT's function),
;;; fpt_ fpa_ fpz_ (THETA-PARALLELOGRAM).  None folds onto a class name, an accessor or a registered constant.
;;; Dependencies: road-juxtaposition.scm (JUXTA), segments-triangles.scm (SEG-PATH, SEG-DERIV, SEG-INT),
;;; ca8-theta.scm (LATTICE-R, LATTICE-I, THETA-RHO).

(def-functoid 'QUAD-ROAD '(qra_ qrb_ qrc_ qrd_)
  '(JUXTA (JUXTA (JUXTA (SEG-PATH qra_ qrb_)
                        (VNB-LAMBDA trs_ (CCINT 1 2) ((SEG-PATH qrb_ qrc_) (- trs_ 1)))
                        0 1 2)
                 (VNB-LAMBDA trs_ (CCINT 2 3) ((SEG-PATH qrc_ qrd_) (- trs_ 2)))
                 0 2 3)
          (VNB-LAMBDA trs_ (CCINT 3 4) ((SEG-PATH qrd_ qra_) (- trs_ 3)))
          0 3 4))

(notation! 'QUAD-ROAD 'kind 'functoid 'arity 4
           'english "the quadrilateral road through $1, $2, $3, $4")

(def-functoid 'QUAD-ROAD-DERIV '(qra_ qrb_ qrc_ qrd_)
  '(JUXTA (JUXTA (JUXTA (SEG-DERIV qra_ qrb_)
                        (VNB-LAMBDA trs_ (CCINT 1 2) ((SEG-DERIV qrb_ qrc_) (- trs_ 1)))
                        0 1 2)
                 (VNB-LAMBDA trs_ (CCINT 2 3) ((SEG-DERIV qrc_ qrd_) (- trs_ 2)))
                 0 2 3)
          (VNB-LAMBDA trs_ (CCINT 3 4) ((SEG-DERIV qrd_ qra_) (- trs_ 3)))
          0 3 4))

(notation! 'QUAD-ROAD-DERIV 'kind 'functoid 'arity 4
           'english "the derivative of the quadrilateral road through $1, $2, $3, $4")

(def-functoid 'QUAD-INT '(qif_ qra_ qrb_ qrc_ qrd_)
  '(+ (+ (+ (SEG-INT qif_ qra_ qrb_) (SEG-INT qif_ qrb_ qrc_)) (SEG-INT qif_ qrc_ qrd_)) (SEG-INT qif_ qrd_ qra_)))

(notation! 'QUAD-INT 'kind 'functoid 'arity 5
           'english "the integral of $1 around the quadrilateral $2 $3 $4 $5")

(def-functoid 'THETA-PARALLELOGRAM '(fpt_ fpa_)
  '(SEP fpz_ CC
     (AND (<= 0 (LATTICE-R fpt_ (- fpz_ fpa_)))
     (AND (< (LATTICE-R fpt_ (- fpz_ fpa_)) THETA-RHO)
     (AND (<= 0 (LATTICE-I fpt_ (- fpz_ fpa_)))
          (< (LATTICE-I fpt_ (- fpz_ fpa_)) THETA-RHO))))))

(notation! 'THETA-PARALLELOGRAM 'kind 'functoid 'arity 2
           'english "the fundamental parallelogram of the theta lattice of $1 based at $2")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'QUAD-ROAD 'tex "\\gamma[{$1}, {$2}, {$3}, {$4}]")
(notation! 'QUAD-ROAD-DERIV 'tex "\\gamma'[{$1}, {$2}, {$3}, {$4}]")
(notation! 'QUAD-INT 'tex "\\int_{\\gamma[{$2}, {$3}, {$4}, {$5}]} {$1}")
(notation! 'THETA-PARALLELOGRAM 'tex "P_{\\Omega({$1})}({$2})")
