import CutOverlaps.BandTest

/-! Total cost of words in conditional balls of small mass.
The additive loss is one bit, independently of the metric,
the observation alphabet, and the spelling length. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components

variable {Ω M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X O R : Cells Ω} {F : Ω → M} {r β t : ℝ}

theorem band_mass (h : X.refines R) (known : Knows X F)
    (tests : Tests μ X O R F r β (tolerance t / 2)) (nt : 0 ≤ t) :
    β*t*μ.real (light μ R F r (tolerance t / 2)) ≤ 1 + cmi μ X O R := by
  let D := light μ R F r (tolerance t / 2)
  have stable : Decision.Stable X D := light_stable h known
  have mass : ∑ U ∈ X.parts, μ.real U = 1 := by
    simpa only [univ_inter,probReal_univ] using X.mass_sum μ MeasurableSet.univ
  rw [cmi_symm μ X O R,total μ h O,←mass,←Finset.sum_add_distrib,
    ←X.mass_sum μ stable.measurable,Finset.mul_sum]
  refine Finset.sum_le_sum fun U mem => ?_
  rcases (D ∩ U).eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [empty,measureReal_empty,mul_zero]
    exact add_nonneg measureReal_nonneg (row_nonneg μ h O U mem)
  rw [←X.eq_of_mem mem hx.2,inter_eq_right.mpr (stable x hx.1),add_comm]
  exact light_price h known tests nt hx.1

end CutOverlaps.Signal
