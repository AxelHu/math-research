import MultiplicativeConvolutions.IntegerGridMarginal
import MultiplicativeConvolutions.CanonicalRateParameters
import MultiplicativeConvolutions.EntropyGridGrowth

/-! The true real integer grid has lower entropy dimension at most one on a bounded support, and zero on a point mass. -/
noncomputable section
namespace MultiplicativeConvolutions.ScalarEntropyDimension
open MeasureTheory Set Filter
open scoped Classical
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.FiniteEntropyChain MultiplicativeConvolutions.GlobalAnalyticSublevel
theorem marginal_upper (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ) {t : ℝ} (ht : 0≤t) :
    marginalEntropy ν B t≤t+Real.log (4*(B:ℝ)+3) := by
  have hm : Measurable (scalarGrid B t):=(measurable_of_countable (clipCoordinate _)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have h:=obsEntropy_le_log ν _ hm
  have hg:=log_grid_growth (Fin 1) B ht
  unfold logGridSize at hg
  have hc (K : ℕ) : Fintype.card (GridCoordinate K)=2*K+1:=by
    rw [Fintype.card_coe,Int.card_Icc];omega
  simp only [card_gridWord,Fintype.card_fin,pow_one,Nat.cast_one,one_mul] at hg
  exact (by simpa only [marginalEntropy,hc] using h : marginalEntropy ν B t≤Real.log ((2*radius B t+1:ℕ):ℝ)).trans hg

theorem lower_dimension_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ)
    (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) : lowerDimension ν≤1 := by
  by_contra! bad
  obtain ⟨u,h1,hu⟩:=exists_between bad
  let L:=Real.log (4*(B:ℝ)+3)
  obtain ⟨t,⟨ht,hT⟩,hD⟩:=(((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (L/(u-1)))).and
    (dimension_eventual_bound ν B hB hu)).exists
  have ha:= (div_lt_iff₀ (sub_pos.mpr h1)).mp hT
  have hb:= (lt_div_iff₀ ht).mp hD
  have H:=marginal_upper ν B ht.le
  change marginalEntropy ν B t≤t+L at H
  nlinarith only [ha,hb,H]

theorem coded_dimension_le_one {E : Set ℝ} {m : ℕ} [NeZero m] (C : CodingData E m)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] : lowerDimension (rawLaw C μ)≤1 :=
  lower_dimension_le_one _ _ (original_bound C μ ⌈C.D+|C.center|⌉₊ (Nat.le_ceil _))

theorem dirac_dimension (c : ℝ) : lowerDimension (Measure.dirac c)=0 := by
  have he (t : ℝ) : integerEntropy (Measure.dirac c) t=0:=by
    have hz (z : ℤ) : entropyTerm (((Measure.dirac c) {x : ℝ | ⌊Real.exp t*x⌋=z}).toReal)=0:=by

      have hS : MeasurableSet {x : ℝ | ⌊Real.exp t*x⌋=z}:=
        (Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton z)
      rw [Measure.dirac_apply' _ hS]
      by_cases hc : c∈{x : ℝ | ⌊Real.exp t*x⌋=z}<;>simp [Set.indicator,hc,entropyTerm]
    simp only [integerEntropy,hz,tsum_zero]
  simp [lowerDimension,he]
end MultiplicativeConvolutions.ScalarEntropyDimension
