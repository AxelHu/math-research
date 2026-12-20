import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Three independent inputs for the final proposition of paper 258. -/
namespace TwoStrips.CircleAtoms

open Set MeasureTheory
open scoped ENNReal

abbrev C := AddCircle (1 : ℝ)

/-- A point of mass strictly greater than half is fixed by each measure-preserving
multiplier: its image has at least as much mass, and there cannot be two such points. -/
private theorem heavy_fixed (ν : Measure C) [IsProbabilityMeasure ν] (k : ℕ)
    (hk : ν.map (fun x : C => k • x) = ν) {z : C} (hz : 1 / 2 < ν {z}) :
    k • z = z := by
  have hm : Measurable (fun x : C => k • x) := (continuous_id.const_smul k).measurable
  have hmono : ν {z} ≤ ν {k • z} := calc
    ν {z} ≤ ν ((fun x : C => k • x) ⁻¹' {k • z}) :=
      measure_mono (Set.singleton_subset_iff.mpr rfl)
    _ = ν.map (fun x : C => k • x) {k • z} :=
      (Measure.map_apply hm (measurableSet_singleton _)).symm
    _ = _ := by rw [hk]
  by_contra hne
  have hd : Disjoint ({k • z} : Set C) {z} := Set.disjoint_singleton.mpr hne
  have hlt : (1 : ℝ≥0∞) < ν {k • z} + ν {z} := calc
    (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    _ < _ := ENNReal.add_lt_add (hz.trans_le hmono) hz
  rw [← measure_union hd (measurableSet_singleton _)] at hlt
  exact (not_lt_of_ge (prob_le_one : ν (({k • z} : Set C) ∪ {z}) ≤ 1)) hlt

/-- Each summand law gives every singleton mass at most one half. -/
theorem singleton_le_half (P : ℕ) (_hP : 2 ≤ P) (ν : Measure C) [IsProbabilityMeasure ν]
    (hPmap : ν.map (fun z : C => P • z) = ν)
    (hQmap : ν.map (fun z : C => (2 * P + 1) • z) = ν)
    (hgrid : ν {z : C | (P + 1) • z = 0} = 0) (z : C) : ν {z} ≤ 1 / 2 := by
  by_contra! hz
  have hp := heavy_fixed ν P hPmap hz
  have hq := heavy_fixed ν (2 * P + 1) hQmap hz
  rw [add_nsmul, one_nsmul, Nat.mul_comm 2 P, mul_nsmul, hp, two_nsmul] at hq
  have ht : z + z = 0 := add_right_cancel (b := z) (by simpa only [zero_add] using hq)
  have hg : (P + 1) • z = 0 := by rw [add_nsmul, hp, one_nsmul, ht]
  have hm : ν {z} ≤ ν {x : C | (P + 1) • x = 0} :=
    measure_mono (Set.singleton_subset_iff.mpr hg)
  rw [hgrid] at hm
  exact (not_lt_of_ge (zero_le (1 / 2 : ℝ≥0∞))) (hz.trans_le hm)

/-- The representative in the half-open interval [-1/2,1/2). -/
noncomputable def realLift (z : C) : ℝ :=
  (AddCircle.measurableEquivIco 1 (-(1/2)) z).val

theorem measurable_realLift : Measurable realLift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 (-(1/2))).measurable

theorem coe_realLift (z : C) : (realLift z : C) = z :=
  (AddCircle.equivIco (1 : ℝ) (-(1/2))).symm_apply_apply z

theorem abs_realLift (z : C) : |realLift z| = ‖z‖ := by
  have hb : realLift z ∈ Ico (-(1/2)) (-(1/2) + 1) :=
    (AddCircle.measurableEquivIco 1 (-(1/2)) z).property
  have ha : |realLift z| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    exact ⟨hb.1, by linarith [hb.2]⟩
  exact ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 ha).symm.trans
    (congrArg (fun w : C => ‖w‖) (coe_realLift z))

/-- Bundled real-section statement for callers that only need an existential input. -/
theorem exists_measurable_realLift :
    ∃ R : C → ℝ, Measurable R ∧ (∀ z, (R z : C) = z) ∧ (∀ z, |R z| = ‖z‖) :=
  ⟨realLift, measurable_realLift, coe_realLift, abs_realLift⟩

/-- Squared first absolute moment bounded by the circle energy; neither invariance
nor exclusion of the division grid is required. -/
theorem sq_integral_norm_le (ν : Measure C) [IsProbabilityMeasure ν] :
    (∫ z : C, ‖z‖ ∂ν) ^ 2 ≤ ∫ z : C, ‖z‖ ^ 2 ∂ν := by
  have h₁ : Continuous (fun z : C => ‖z‖) := continuous_norm
  have h₂ : Continuous (fun z : C => ‖z‖ ^ 2) := h₁.pow 2
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_Ici
    (.of_forall fun z => norm_nonneg z)
    (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end TwoStrips.CircleAtoms
