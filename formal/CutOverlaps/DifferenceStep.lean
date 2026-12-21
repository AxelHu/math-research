import CutOverlaps.DifferenceControl

/-! Explicit propagation of the observation error and of the
last divided-difference remainder. -/

noncomputable section
namespace CutOverlaps.Interpolate

variable {X : Type*} {V : X → ℂ} {f : ℂ → ℂ} {D b E F C : ℝ}

theorem lift (a : X) (h : Control V (dslope f (V a)) b F)
    (sample : ‖f (V a)‖ ≤ E) (nn : 0 ≤ b) (pd : 0 ≤ D)
    (width : ∀ x, dist (V x) (V a) ≤ D*b) :
    Control V f b (E+(1+D)*(b*F)) := by
  have fe := h.amount
  have ne := (norm_nonneg _).trans sample
  refine ⟨by positivity,?_,?_⟩
  · intro x
    have d : dist (f (V x)) (f (V a)) ≤ D*b*F := by
      rw [←Distortion.distance]
      exact mul_le_mul (width x) (h.height x) (norm_nonneg _) (mul_nonneg pd nn)
    rw [dist_eq_norm] at d
    have room := add_le_add d sample
    have eq : ‖f (V x)‖ ≤ ‖f (V x)-f (V a)‖ + ‖f (V a)‖ := by
      simpa using norm_add_le (f (V x)-f (V a)) (f (V a))
    linarith only [eq,room,mul_nonneg nn fe]
  intro x y
  have high := (variation f (V a) (V x) (V y)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.height x) dist_nonneg)
      (mul_le_mul_of_nonneg_right (width y) dist_nonneg))
  have price := mul_le_mul_of_nonneg_left (h.variation x y) (mul_nonneg pd nn)
  linarith only [mul_le_mul_of_nonneg_left high nn,price,
    mul_nonneg ne (dist_nonneg (x := V x) (y := V y))]

theorem amount (q : ℕ) (pb : 0 < b) (pd : 0 ≤ D) (pc : 0 ≤ C) (pe : 0 ≤ E) :
    E+(1+D)*(b*(C*(2*D*E/b+b^q))) ≤ (1+(1+D)*C*(2*D+1))*(E+b^(q+1)) := by
  have eq : b*(C*(2*D*E/b+b^q)) = C*(2*D*E+b^(q+1)) := by
    field_simp
    ring
  rw [eq]
  have high : 2*D*E+b^(q+1) ≤ (2*D+1)*(E+b^(q+1)) := by
    linarith only [pe,mul_nonneg pd (pow_nonneg pb.le (q+1))]
  have room := mul_le_mul_of_nonneg_left high (mul_nonneg (add_nonneg zero_le_one pd) pc)
  linarith only [room,pow_nonneg pb.le (q+1)]

end CutOverlaps.Interpolate
