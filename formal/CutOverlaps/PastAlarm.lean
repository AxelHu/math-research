import CutOverlaps.PastFlags

/-! A history predicts at most one unit of future mass.
On exceptional histories we suppress alarms whenever the
positive part of the vector has total mass larger than one.
This gives a pointwise statement, even at null histories. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Cells Ω)
variable (D : ℝ)

def capacity (x : Ω) := ∑ U ∈ C.parts, max 0 (posterior G μ U x)

def alarm (U : Set Ω) :=
  {x | D * μ.real U < posterior G μ U x ∧ capacity G μ C x ≤ 1}

omit [IsProbabilityMeasure μ] in
theorem alarm_known (U : Set Ω) : MeasurableSet[G] (alarm G μ C D U) := by
  have cap : Measurable[G] (capacity G μ C) := Finset.measurable_fun_sum _ fun V _ =>
    measurable_const.max (posterior_known G μ V)
  exact (measurableSet_lt measurable_const (posterior_known G μ U)).inter
    (measurableSet_le cap measurable_const)

theorem alarm_budget (x : Ω) :
    D * μ.real {y | x ∈ alarm G μ C D (C.atPoint y)} ≤ 1 := by
  let T (U : Set Ω) := { _y : Ω | x ∈ alarm G μ C D U }
  change D * μ.real (caught C T) ≤ 1
  have mt (U) : MeasurableSet (T U) := by
    unfold T
    by_cases h : x ∈ alarm G μ C D U <;> simp [h]
  by_cases ok : capacity G μ C x ≤ 1
  · rw [←C.mass_sum μ (caught_meas C T mt),mul_sum]
    refine le_trans (sum_le_sum fun U hU => ?_) ok
    rw [caught_inter C T hU]
    by_cases m : x ∈ alarm G μ C D U
    · simp only [T,m,Set.setOf_true,Set.univ_inter]
      exact m.1.le.trans (le_max_right _ _)
    simp [T,m]
  have eq : caught C T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy => ok hy.2
  rw [eq,measureReal_empty,mul_zero]
  exact zero_le_one

omit [IsProbabilityMeasure μ] in
theorem alarm_off {x : Ω} (hx : regular G μ C x) {U : Set Ω}
    (safe : x ∉ alarm G μ C D U) : posterior G μ U x ≤ D * μ.real U := by
  refine not_lt.mp fun m => safe ⟨m,?_⟩
  apply le_trans _ hx.2.le
  exact sum_le_sum fun V hV => (max_eq_right (hx.1 V hV).1).le

end CutOverlaps.Dictionary.Past
