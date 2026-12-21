import BarrierFronts.Product

/-!
# Explicit tail correction under a finite second moment

A probability bound in terms of the second moment below U suffices
to read off the change in the leading cost of a wide interval.
-/

namespace BarrierFronts.Law

open Real MeasureTheory Set Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Law μ) [IsProbabilityMeasure μ]

def second := ∫ z, D.X z ^ 2 ∂μ

def tail (U : ℝ) := ∫ z, (if U < |D.X z| then D.X z ^ 2 else 0) ∂μ

omit [IsProbabilityMeasure μ] in
theorem second_nonneg : 0 ≤ D.second := integral_nonneg (fun _ ↦ sq_nonneg _)

theorem second_cut {U : ℝ} (hs : Integrable (fun z ↦ D.X z ^ 2) μ) :
    D.moment U 2 = D.second - D.tail U ∧ D.moment U 2 ∈ Icc (0:ℝ) D.second := by
  have h (z : Ω) : 0 ≤ D.cut U 2 z ∧ D.cut U 2 z ≤ D.X z ^ 2 := by
    unfold cut
    split <;> simp [sq_nonneg]
  refine ⟨?_,integral_nonneg (fun z ↦ (h z).1),
    integral_mono (D.cut_integrable U 2) hs (fun z ↦ (h z).2)⟩
  have he : D.tail U = D.second - D.moment U 2 := by
    rw [tail,second,moment,← integral_sub hs (D.cut_integrable U 2)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : |D.X z| ≤ U
    · simp [cut,hz,not_lt.mpr hz]
    · simp [cut,hz,lt_of_not_ge hz]
  linarith

theorem mass_cut {U : ℝ} (hu : 0 < U)
    (hs : Integrable (fun z ↦ D.X z ^ 2) μ) :
    1-D.moment U 0 ≤ D.second / U^2 := by
  have he : (∫ z, 1 - D.cut U 0 z ∂μ) ≤ ∫ z, D.X z^2 / U^2 ∂μ := by
    apply integral_mono ((integrable_const _).sub (D.cut_integrable U 0)) (hs.div_const _)
    intro z
    simp only [Pi.sub_apply,cut]
    split
    · simp only [pow_zero,sub_self]
      positivity
    next hz =>
      rw [sub_zero,one_le_div (by positivity)]
      exact (pow_le_pow_left₀ hu.le (lt_of_not_ge hz).le 2).trans_eq (sq_abs _)
  rw [integral_sub (integrable_const _) (D.cut_integrable U 0),integral_div] at he
  simpa only [integral_const,probReal_univ,one_smul] using he

theorem first_cut {U : ℝ} (hu : 0 < U)
    (hs : Integrable (fun z ↦ D.X z ^ 2) μ) (hm : ∫ z, D.X z ∂μ = 0) :
    |D.moment U 1| ≤ D.second / U := by
  have hi : Integrable D.X μ := by
    apply (hs.add (integrable_const (1:ℝ))).mono' D.measurable.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,Pi.add_apply]
    nlinarith [sq_abs (D.X z),sq_nonneg (|D.X z| - 1)]
  have he : (∫ z, |D.cut U 1 z - D.X z| ∂μ) ≤ ∫ z, D.X z ^ 2 / U ∂μ := by
    apply integral_mono_of_nonneg _ (hs.div_const _)
    · filter_upwards with z
      unfold cut
      split
      · simp only [pow_one,sub_self,abs_zero]
        positivity
      next hz =>
        rw [zero_sub,abs_neg,le_div_iff₀ hu]
        exact (mul_le_mul_of_nonneg_left (lt_of_not_ge hz).le
          (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])
    · exact Eventually.of_forall fun z ↦ abs_nonneg _
  have hh := (abs_integral_le_integral_abs (f := fun z ↦ D.cut U 1 z - D.X z) (μ := μ)).trans he
  rw [integral_sub (D.cut_integrable U 1) hi,hm,sub_zero,integral_div] at hh
  exact hh

theorem variance_lower {U : ℝ} (hu : 0 < U)
    (hs : Integrable (fun z ↦ D.X z ^ 2) μ) (hm : ∫ z, D.X z ∂μ = 0) :
    D.second - D.tail U - 2 * (D.second / U)^2 ≤ D.variance U := by
  have h := D.second_cut (U := U) hs
  have he := mul_le_mul_of_nonneg_right (D.mass_cut hu hs) h.2.1
  have hp := D.second_nonneg
  have hi := mul_le_mul_of_nonneg_left h.2.2
    (div_nonneg hp (sq_nonneg U))
  have hb := pow_le_pow_left₀ (abs_nonneg _) (D.first_cut hu hs hm) 2
  rw [sq_abs] at hb
  rw [← h.1,variance]
  have hh : D.second / U^2 * D.second = (D.second/U)^2 := by
    field_simp
  linarith

theorem tail_bound {W U : ℝ} (hw : 0 < W) (hu : 0 < U)
    (hs : Integrable (fun z ↦ D.X z ^ 2) μ) (hm : ∫ z, D.X z ∂μ = 0)
    (n : ℕ) (x : ℝ) :
    ((product μ n).real (D.path W n x)) ^ 2 ≤
      exp (-((π/(W+1+8*U))^2 * (D.second - D.tail U - 2*(D.second/U)^2)) * n) *
        (W+1) := by
  apply (D.probability_bound hw hu.le n x).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm _ (n:ℝ), exp_nat_mul]
  apply pow_le_pow_left₀ (D.factor_nonnegative (by positivity : 0 < W+1) hu.le)
  apply le_trans _ (add_one_le_exp _)
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left (D.variance_lower hu hs hm)
    (sq_nonneg (π/(W+1+8*U)))]

end

end BarrierFronts.Law
