import SpectralThresholds.Best

/-! Under ergodicity a little-oh rate suffices, with no summability. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

open scoped Topology

variable [IsProbabilityMeasure μ] {e : α → ℂ} {b : ℕ}

lemma residual_constant (hT : Ergodic T μ) (e : α → ℂ) (F : Packet μ T) :
    ∀ᵐ x ∂μ, residual e F x = squaredError e F := by
  have hm := residual_measurable e F
  have hmeas := hm.mono (invariants_le T) le_rfl
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hmeas.aestronglyMeasurable
    (EventuallyEq.of_eq (comp_eq_of_measurable_invariants hm))
  have hi : squaredError e F = c := by
    calc
      _ = ∫ x, residual e F x ∂μ := (integral_condExp (invariants_le T)).symm
      _ = ∫ _ : α, c ∂μ := integral_congr_ae hc
      _ = c := by simp
  rw [hi]
  exact hc

theorem periodic_ergodic (he : Coordinate μ T b e) (hinj : Injective e)
    (hT : Ergodic T μ)
    (hs : Tendsto (fun j : ℕ => (2:ℝ)^j * bestSq μ T e (2^j)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ h : ℕ, 0 < h ∧ T^[h] x = x := by
  choose F hc ha using fun j : ℕ =>
    approximate μ T e (2^j) (show 0 < (1/4:ℝ)^j by positivity)
  have ht : Tendsto (fun j : ℕ => (2:ℝ)^j * squaredError e (F j)) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
    have hv := hs.add hh
    rw [add_zero] at hv
    refine squeeze_zero (fun j => mul_nonneg (by positivity) (squaredError_nonneg _ _))
      (fun j => ?_) hv
    refine (mul_le_mul_of_nonneg_left (ha j) (show 0 ≤ (2:ℝ)^j by positivity)).trans ?_
    rw [mul_add, ← mul_pow]
    norm_num
  have heq : ∀ᵐ x ∂μ, ∀ j, residual e (F j) x = squaredError e (F j) :=
    ae_all_iff.mpr fun j => residual_constant hT e (F j)
  filter_upwards [periodic_of_conditional he hinj F hc, heq] with x hx hx'
  apply hx
  rw [show (fun j => residual e (F j) x) = fun j => squaredError e (F j) from funext hx']
  exact small_of_tendsto b ht

end SpectralThresholds
