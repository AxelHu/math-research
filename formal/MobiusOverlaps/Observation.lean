import MobiusOverlaps.Report

/-! An unrestricted observation is tested by every finite
measurable partition of its value space. All bounds are uniform
in the partition. No uniform bound on the number of cells is
required. -/

noncomputable section
open MeasureTheory Set Real
namespace MobiusOverlaps.Cuts

variable {U V R X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype U] [Fintype V] [Fintype R] [Nonempty U]

theorem Table.upper (T : Table U V R) : T.cmi ≤ 1 + log (Table.width U) := by
  have h (x : Atom U V R) : T.localInfo x ≤ T.tailCost x + T.mass x * log (Table.width U) := by
    rcases (T.nonneg x).eq_or_lt with e|e
    · simp [Table.localInfo,Table.tailCost,←e]
    · exact T.discarded_cell x e
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,T.total,one_mul]
  exact add_le_add T.tail_cost le_rfl

structure Observation (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  value : X → Y
  meas : Measurable value

structure Partition (Y : Type*) [MeasurableSpace Y] where
  n : ℕ
  labels : Readout Y (Fin (n+1))

def constantPartition (Y : Type*) [MeasurableSpace Y] : Partition Y where
  n := 0
  labels := ⟨fun _ => 0,by intro a; fin_cases a; simp⟩

namespace Observation

variable (u : Readout X U) (z : Observation X Y) (r : Readout X R)
  (P : Measure X) [IsProbabilityMeasure P]

def test (f : Partition Y) : Readout X (Fin (f.n+1)) where
  value x := f.labels.value (z.value x)
  meas a := z.meas (f.labels.meas a)

def cmi := ⨆ f : Partition Y, (report u (z.test f) r).information P

theorem test_le (f : Partition Y) :
    (report u (z.test f) r).information P ≤ z.cmi u r P := by
  refine le_ciSup (f := fun f => (report u (z.test f) r).information P) ?_ f
  exact ⟨1 + log (Table.width U),by rintro _ ⟨g,rfl⟩; exact
    ((report u (z.test g) r).table P).upper⟩

theorem nonneg : 0 ≤ z.cmi u r P :=
  (((report u (z.test (constantPartition Y)) r).table P).cmi_nonneg).trans
    (z.test_le u r P (constantPartition Y))

theorem compare {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C η : ℝ} (hc : 1 ≤ C) (he : 0 ≤ η) (h : Controls P Q C η) :
    z.cmi u r Q ≤ (2*C) * z.cmi u r P + 3*(2*C)+3 + (2*η) * log (Table.width U) := by
  letI : Nonempty (Partition Y) := ⟨constantPartition Y⟩
  have d : 0 < C := zero_lt_one.trans_le hc
  apply ciSup_le
  intro f
  refine ((report u (z.test f) r).comparison hc he h).trans ?_
  gcongr
  exact z.test_le u r P f

end Observation
end MobiusOverlaps.Cuts
