import CutOverlaps.PastTransfer
import MobiusOverlaps.Mutual

/-! The posterior is a probability vector almost everywhere.
It is essential to use one vector per past, including for
splices at which the observed label has changed. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Cells Ω)

def regular (x : Ω) :=
  (∀ U ∈ C.parts, 0 ≤ posterior G μ U x ∧ posterior G μ U x ≤ 1) ∧
    ∑ U ∈ C.parts, posterior G μ U x = 1

omit [IsProbabilityMeasure μ] in
theorem posterior_known (U : Set Ω) :
    Measurable[G] (posterior G μ U) :=
  stronglyMeasurable_condExp.measurable

variable {G}

theorem regular_ae (sub : G ≤ M) : ∀ᵐ x ∂μ, regular G μ C x := by
  let f (U : Set Ω) := U.indicator (fun _ => (1:ℝ))
  have z : (∑ U ∈ C.parts, f U) = fun _ => (1:ℝ) := by
    funext x
    rw [sum_apply,sum_eq_single_of_mem (C.atPoint x)
      (show C.atPoint x ∈ C.parts from C.finite.mem_toFinset.mpr (Set.mem_range_self x))]
    · exact Set.indicator_of_mem (C.mem x) _
    intro U hU ne
    exact Set.indicator_of_notMem (fun h => ne (C.eq_of_mem hU h).symm) _
  have wz := condExp_finset_sum
    (show ∀ U ∈ C.parts, Integrable (f U) μ from fun U hU =>
      (integrable_const _).indicator (C.part_meas hU)) G
  rw [z,condExp_const sub] at wz
  have nonneg : ∀ᵐ x ∂μ, ∀ U ∈ C.parts, 0 ≤ posterior G μ U x ∧ posterior G μ U x ≤ 1 := by
    exact (ae_ball_iff (p := fun x U _ => 0 ≤ posterior G μ U x ∧ posterior G μ U x ≤ 1)
      C.parts.countable_toSet).mpr <| by
      exact fun U h => within μ sub (C.part_meas h)
  filter_upwards [nonneg,wz] with x h y
  rw [sum_apply] at y
  exact ⟨h,y.symm⟩

theorem entropyAt_nonneg (sub : G ≤ M) :
    ∀ᵐ x ∂μ, 0 ≤ entropyAt G μ C x := by
  filter_upwards [regular_ae μ C sub] with x hx
  refine sum_nonneg fun U hU => ?_
  obtain ⟨lo,hi⟩ := hx.1 U hU
  exact mul_nonneg lo (bits_nonneg lo hi)

end CutOverlaps.Dictionary.Past
