import DependentRotations.WeakMomentMinimum

/-!
# Recovering a limiting direction from a first order displacement
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalize_error {X y : V} (hx : ‖X‖ = 1) {t ε : ℝ} (ht : 0 < t)
    (h : ‖y - t • X‖ < t) (hε : 2 * ‖y - t • X‖ < t * ε) :
    0 < ‖y‖ ∧ ‖unitDirection y - X‖ < ε := by
  have hx' : ‖t • X‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hx,mul_one]
  have hy : 0 < ‖y‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he,zero_sub,norm_neg,hx'] at h
    exact h.false
  refine ⟨hy,?_⟩
  have he : t • (unitDirection y - X) =
      (t-‖y‖) • unitDirection y + (y - t • X) := by
    rw [smul_sub,sub_smul,scale_direction hy]
    abel
  have hi := abs_norm_sub_norm_le (t • X) y
  rw [hx',norm_sub_rev] at hi
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,he]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,unitDirection_norm hy,mul_one,Real.norm_eq_abs,Real.norm_of_nonneg ht.le]
  linarith

theorem small_scale {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ A*t < ε ∧ A*Real.sqrt t < 1 ∧ 2*A*Real.sqrt t < ε := by
  let u := min 1 ε / (4*(A+1))
  have hp : 0 < u := by unfold u; positivity
  have hu : u * (4*(A+1)) = min 1 ε := div_mul_cancel₀ _ (by positivity)
  have hu₁ := hu.trans_le (min_le_left _ _)
  have hu₂ := hu.trans_le (min_le_right _ _)
  have hn := mul_nonneg hp.le ha
  have hs : u ≤ 1 := by nlinarith
  refine ⟨u^2,by positivity,by nlinarith,?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left (show u^2 ≤ u by nlinarith) ha
    nlinarith
  · rw [Real.sqrt_sq hp.le]
    nlinarith
  · rw [Real.sqrt_sq hp.le]
    nlinarith

end DependentRotations.Mixing.Single
