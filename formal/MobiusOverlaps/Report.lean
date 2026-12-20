import MobiusOverlaps.DensityBound
import MobiusOverlaps.Uniform
import Mathlib.MeasureTheory.Measure.Real

/-! The atoms are measured events on the original probability
space. There is no common support or positive-atom assumption. -/

noncomputable section
open MeasureTheory Set Real
open scoped Classical
namespace MobiusOverlaps.Cuts

structure Readout (X A : Type*) [MeasurableSpace X] where
  value : X → A
  meas : ∀ a, MeasurableSet {x | value x = a}

variable {U V R X : Type*} [MeasurableSpace X] [Fintype U] [Fintype V] [Fintype R]

def report (u : Readout X U) (v : Readout X V) (r : Readout X R) :
    Readout X (Atom U V R) where
  value x := (u.value x,v.value x,r.value x)
  meas := by
    rintro ⟨i,j,k⟩
    simpa only [Prod.mk.injEq,Set.setOf_and] using (u.meas i).inter ((v.meas j).inter (r.meas k))

namespace Readout

variable (f : Readout X (Atom U V R)) (P : Measure X) [IsProbabilityMeasure P]

def event (F : Finset (Atom U V R)) := ⋃ i ∈ F, {x | f.value x = i}

omit [Fintype U] [Fintype V] [Fintype R] in
theorem event_measurable (F : Finset (Atom U V R)) : MeasurableSet (f.event F) :=
  F.measurableSet_biUnion fun i _ => f.meas i

omit [Fintype U] [Fintype V] [Fintype R] in
theorem event_mass (F : Finset (Atom U V R)) :
    ∑ i ∈ F, P.real {x | f.value x = i} = P.real (f.event F) := by
  symm
  apply measureReal_biUnion_finset
  · intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb => ne ((Eq.symm ha).trans hb)
  · exact fun i _ => f.meas i
  · exact fun _ _ => measure_ne_top _ _

def table : Table U V R where
  mass i := P.real {x | f.value x = i}
  nonneg _ := measureReal_nonneg
  total := by
    rw [f.event_mass]
    have h : f.event Finset.univ = univ := by
      ext x
      simp [event]
    rw [h,probReal_univ]

def information := (f.table P).cmi

theorem comparison {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Nonempty U] {C η : ℝ} (hc : 1 ≤ C) (he : 0 ≤ η) (h : Controls P Q C η) :
    f.information Q ≤ (2*C) * f.information P + 3*(2*C)+3 +
      (2*η) * log (Table.width U) := by
  let A := f.table P
  let B := f.table Q
  let F := A.heavy B (2*C)
  have d : 0 < C := zero_lt_one.trans_le hc
  have e := h.event d.le he (f.event_measurable F)
  rw [← f.event_mass,← f.event_mass] at e
  have t := A.heavy_small B (C := C) (D := 2*C) (η := η) e le_rfl
  exact (A.density_bound B (D := 2*C) (by positivity)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right t (log_nonneg (Table.width_one U))))

end Readout
end MobiusOverlaps.Cuts
