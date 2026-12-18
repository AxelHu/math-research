import ConditionalPowers.WeightedBandTail

/-! The cylinder criterion is preserved by refinement, as a consequence
of taking the L¹ norm only after combining compatible child laws. -/
namespace ConditionalPowers.WeightedRefinement

open MeasureTheory
open scoped ENNReal NNReal

variable {Y I J : Type*} [MeasurableSpace Y] [Fintype I] [Fintype J] [DecidableEq I]

/-- When each weighted coarse cylinder band is the sum of its weighted
child bands, the aggregate coarse L¹ mass is no larger than the fine
one. Cancellations are permitted, and the refinement is uniform
over the entire partition at this frequency. -/
theorem weighted_lintegral_le_of_refinement (base : Measure Y) (parent : J → I)
    (p : I → ℝ≥0) (q : J → ℝ≥0) (f : I → Y → ℝ) (g : J → Y → ℝ)
    (hg : ∀ j, AEMeasurable (g j) base)
    (h : ∀ i y, (p i : ℝ)*f i y = ∑ j ∈ Finset.univ.filter (fun j => parent j=i),
      (q j : ℝ)*g j y) :
    (∑ i, (p i : ℝ≥0∞)*(∫⁻ y, ‖f i y‖ₑ ∂base)) ≤
      ∑ j, (q j : ℝ≥0∞)*(∫⁻ y, ‖g j y‖ₑ ∂base) := by
  classical
  let C (i : I) : Finset J := Finset.univ.filter fun j => parent j=i
  let A (j : J) := (q j : ℝ≥0∞)*(∫⁻ y, ‖g j y‖ₑ ∂base)
  have hNorm (i : I) (y : Y) : (p i : ℝ≥0∞)*‖f i y‖ₑ ≤
      ∑ j ∈ C i, (q j : ℝ≥0∞)*‖g j y‖ₑ := by
    have h₁ : ‖(p i : ℝ)*f i y‖ₑ ≤ ∑ j ∈ C i, ‖(q j : ℝ)*g j y‖ₑ := by
      rw [h]
      exact enorm_sum_le _ _
    have en (w : ℝ≥0) : ‖(w:ℝ)‖ₑ = (w:ℝ≥0∞) := by
      rw [Real.enorm_of_nonneg (show 0 ≤ (w:ℝ) from w.property)]
      exact ENNReal.ofReal_coe_nnreal
    simpa only [enorm_mul,en] using h₁
  have hI (i : I) : (p i : ℝ≥0∞)*(∫⁻ y, ‖f i y‖ₑ ∂base) ≤ ∑ j ∈ C i, A j := by
    rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine (lintegral_mono (hNorm i)).trans_eq ?_
    rw [lintegral_finset_sum' _ fun j _ => (hg j).enorm.const_mul _]
    exact Finset.sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.coe_ne_top
  apply (Finset.sum_le_sum (fun i _ => hI i)).trans_eq
  simp only [C,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [A]

end ConditionalPowers.WeightedRefinement
