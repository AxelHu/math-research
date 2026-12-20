import TwoLines.Dimensions

/-!
# The vertical projection is the balanced two-point law
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal

variable {N : ℕ} [NeZero N]

theorem law_ae_attractor (N : ℕ) [NeZero N] :
    ∀ᵐ z ∂law N, z ∈ attractor N :=
  ae_iff.mpr (law_attractor_compl N)

theorem level_branch (i : Letter N) :
    (law N).map (Complex.im ∘ f i) = Measure.dirac (height i) := by
  have h : Complex.im ∘ f i =ᵐ[law N] fun _ => height i := by
    filter_upwards [law_ae_attractor N] with z hz
    exact f_im_on (attractor_subset N) (attractor_invEq N) i hz
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

theorem level_preimage (i : Letter N) {S : Set ℝ} (hS : MeasurableSet S) :
    law N (f i ⁻¹' (Complex.im ⁻¹' S)) = Measure.dirac (height i) S := by
  rw [← level_branch i, Measure.map_apply
    (Complex.continuous_im.measurable.comp (f_measurable i)) hS]
  rfl

theorem level_weight (N : ℕ) [NeZero N] : weight N * N = 1/2 := by
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [weight, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      mul_assoc, ENNReal.inv_mul_cancel hn (by simp), ENNReal.div_eq_inv_mul]

theorem projected_law (N : ℕ) [NeZero N] :
    (law N).map Complex.im = (1/2 : ℝ≥0∞) •
      (Measure.dirac (Real.pi/4) + Measure.dirac (-(Real.pi/4))) := by
  ext S hS
  rw [Measure.map_apply Complex.continuous_im.measurable hS,
      law_stationary_apply N (Complex.continuous_im.measurable hS),
      Measure.smul_apply, smul_eq_mul, Measure.add_apply]
  simp_rw [fun i : Letter N => level_preimage i hS]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hp (j : Fin N) : height (true, j) = Real.pi/4 := by simp [height, sign]
  have hm (j : Fin N) : height (false, j) = -(Real.pi/4) := by simp [height, sign, neg_div]
  simp only [hp, hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_add, ← mul_assoc, level_weight]

theorem projected_measure_dimensions (N : ℕ) [NeZero N] :
    dimLower ((law N).map Complex.im) = 0 ∧ dimUpper ((law N).map Complex.im) = 0 := by
  apply dimensions_eq (zero_le _)
  have hs := finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)
  have hm : (law N).map Complex.im (Complex.im '' attractor N) = 1 := by
    rw [Measure.map_apply Complex.continuous_im.measurable hs.measurableSet]
    exact one_le_prob_iff.mp ((law_attractor N).symm.le.trans
      (measure_mono (subset_preimage_image _ _)))
  exact (dimUpper_le hs.measurableSet hm).trans (dimH_finite hs).le

end
end TwoLines
