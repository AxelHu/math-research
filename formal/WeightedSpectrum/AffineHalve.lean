import WeightedSpectrum.AffineEntropy

/-! Dilation by one half takes the invariant interval to the unit
interval. At dyadic scales it deletes exactly one level, including
the possible endpoint atom. -/

noncomputable section
namespace WeightedSpectrum.Affine
open MeasureTheory Finset Filter

def halve (μ : Measure ℝ) : Measure ℝ := μ.map fun x => x/2

theorem measurable_half : Measurable (fun x : ℝ => x/2) :=
  measurable_id.div_const _

instance halve_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (halve μ) :=
  Measure.isProbabilityMeasure_map measurable_half.aemeasurable

theorem dyadic_half (μ : Measure ℝ) (t j : ℕ) :
    dyadic (halve μ) (t+1) j = dyadic μ t j := by
  have he : (fun x : ℝ => x/2) ⁻¹' System.cell (2^(t+1)) j =
      System.cell (2^t) j := by
    ext x
    change ⌊(2 : ℝ)^(t+1)*(x/2)⌋₊ = j ↔ ⌊(2 : ℝ)^t*x⌋₊ = j
    rw [pow_succ, show (2 : ℝ)^t*2*(x/2) = (2 : ℝ)^t*x by ring]
  rw [dyadic, dyadic, halve, measureReal_def,
    Measure.map_apply measurable_half (System.measurable_cell _ _), he, measureReal_def]

namespace System
variable {S : System} {α : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.powerSum_half (h : S.Stationary α μ) (t : ℕ) :
    powerSum (halve μ) (t+1) = powerSum μ t := by
  simp only [powerSum, dyadic_half]
  symm
  refine sum_subset ?_ ?_
  · intro j hj
    simp only [bins, mem_range, pow_succ] at hj ⊢
    omega
  · intro j _ hj
    have hz : dyadic μ t j = 0 := by
      apply measureReal_mono_null _ h.supported
      intro x hx hx'
      have he : ⌊(2 : ℝ)^t*x⌋₊ = j := hx
      exact hj (he ▸ in_bins hx' t)
    rw [hz, root, Real.zero_rpow (by norm_num)]

theorem Stationary.renyi_half (h : S.Stationary α μ) (t : ℕ) :
    renyi (halve μ) (t+1) = renyi μ t := by
  rw [renyi, renyi, h.powerSum_half]

theorem Stationary.half_upper (h : S.Stationary α μ) (hα : 0 ≤ α)
    (hβ : α ≤ 1) (test : S.UpperTest α) : upperDimension (halve μ) ≤ 11/16 := by
  unfold upperDimension
  rw [← limsup_nat_add _ 1]
  have he : (fun t : ℕ => renyi (halve μ) (t+1) / ↑(t+1)) ≤ᶠ[atTop] S.majorant := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
    rw [h.renyi_half]
    exact (div_le_div_of_nonneg_left (h.renyi_nonneg t) (by positivity)
      (by exact_mod_cast Nat.le_succ t)).trans (h.entropy_bound hα hβ test ht)
  have hl := isCoboundedUnder_le_of_le (atTop : Filter ℕ)
    (f := fun t : ℕ => renyi (halve μ) (t+1) / ↑(t+1)) (x := 0)
    (fun t => div_nonneg ((h.renyi_half t).symm ▸ h.renyi_nonneg t) (Nat.cast_nonneg _))
  exact (limsup_le_limsup he hl S.majorant_limit.isBoundedUnder_le).trans_eq
    S.majorant_limit.limsup_eq

end System
end WeightedSpectrum.Affine
