import CoordinateLaws.Sharp

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

theorem optimizer_exists {L : ℝ} (hL : 1 ≤ L) :
    ∃ w : ℝ, 1 ≤ w ∧ w ≤ L ∧ (w - 1) * exp w = L - 1 := by
  let f : ℝ → ℝ := fun w => (w - 1) * exp w
  have hf : Continuous f := (continuous_id.sub continuous_const).mul continuous_exp
  have hlo : f 1 ≤ L - 1 := by simpa [f] using sub_nonneg.mpr hL
  have hhi : L - 1 ≤ f L := le_mul_of_one_le_right
    (sub_nonneg.mpr hL) (one_le_exp (by linarith))
  obtain ⟨w, ⟨hl, hu⟩, hw⟩ := intermediate_value_Icc hL hf.continuousOn
    (show L - 1 ∈ Set.Icc (f 1) (f L) from ⟨hlo, hhi⟩)
  exact ⟨w, hl, hu, hw⟩

theorem uniform_bound {L w q : ℝ} (hL : 0 ≤ L)
    (hw : (w - 1) * exp w = L - 1) (hq : 0 ≤ q) :
    log (1 + q * L) / (1 + q) ≤ L / exp w := by
  have hp := exp_pos w
  have ht : 0 < 1 + q * L := by positivity
  have h := log_le_sub_one_of_pos (div_pos ht hp)
  rw [log_div ht.ne' hp.ne', log_exp, le_sub_iff_add_le, le_div_iff₀ hp] at h
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith

theorem uniform_equality {L w : ℝ} (hL : 1 ≤ L) (hw₁ : 1 ≤ w)
    (hw : (w - 1) * exp w = L - 1) :
    ∃ q : ℝ, 0 ≤ q ∧ log (1 + q * L) / (1 + q) = L / exp w := by
  have hL' : 0 < L := by linarith
  let q := (exp w - 1) / L
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (one_le_exp (by linarith))) hL'.le
  have he : q * L = exp w - 1 := div_mul_cancel₀ _ hL'.ne'
  refine ⟨q, hq, ?_⟩
  rw [show 1 + q * L = exp w by linarith, log_exp, div_eq_div_iff (by positivity) (exp_pos _).ne']
  linarith

/-- An attained maximum of the explicit Abel upper bound.
This is not a claim of exact attainment for the worst table. -/
theorem optimal_order {L : ℝ} (hL : 1 ≤ L) :
    ∃ w q : ℝ, 1 ≤ w ∧ w ≤ L ∧ (w - 1) * exp w = L - 1 ∧ 0 ≤ q ∧
      log (1 + q * L) / (1 + q) = L / exp w ∧
      ∀ t : ℝ, 0 ≤ t → log (1 + t * L) / (1 + t) ≤ L / exp w := by
  obtain ⟨w, hw₁, hw₂, hw⟩ := optimizer_exists hL
  obtain ⟨q, hq, he⟩ := uniform_equality hL hw₁ hw
  exact ⟨w, q, hw₁, hw₂, hw, hq, he, fun _ ht => uniform_bound (by linarith) hw ht⟩

end CoordinateLaws
