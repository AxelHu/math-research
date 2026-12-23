import CutOverlaps.PacketGainSupport

/-! The partial information curve at logarithmic resolution t is
defined on the original independent sample, not on a report space.
The observation is the actual point rounded at floor(2^t) bits. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ} {K : Set unitInterval}
    (ν : Measure A) [IsProbabilityMeasure ν] (r : Realized f segment Unit)

open Phase

def grid (I : Set ℝ) (v : ℕ) : Cells I := by
  let f : I → ℤ := fun z => digit v 0 (max 0 (min 1 z.val))
  have meas : Measurable f :=
    (((measurable_const.max (measurable_const.min measurable_subtype_coe)).add_const 0).div_const
      (period v)).floor
  refine Cells.byLabel f (fun z => meas (measurableSet_singleton z)) ?_
  refine (Set.finite_Icc (digit v 0 0) (digit v 0 1)).subset ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨digit_mono _ _ (le_max_left _ _),
    digit_mono _ _ (max_le zero_le_one (min_le_left _ _))⟩

def precision (t : ℝ) := ⌊Scale.resolution t⌋₊

def location (v : ℕ) := (seen r).read (grid r.core v)

theorem location_at (v : ℕ) (w u : Path A) :
    u ∈ (location r v).atPoint w ↔ digit v 0 (point f u) = digit v 0 (point f w) := by
  change digit v 0 (max 0 (min 1 (r.observation.point u).val)) =
    digit v 0 (max 0 (min 1 (r.observation.point w).val)) ↔ _
  simp only [point_eq r, Function.comp_apply, min_eq_right (r.coded u).2,
    min_eq_right (r.coded w).2,max_eq_right (r.coded u).1,max_eq_right (r.coded w).1]

theorem location_refines {i j : ℕ} (le : i ≤ j) :
    (location r j).refines (location r i) := by
  intro w u h
  rw [location_at]
  exact Phase.nested le ((location_at r _ _ _).mp h)

def observed (t : ℝ) := location r (precision t)

def partialInfo (t : ℝ) :=
  cmi (independent ν) (words A 1) (observed r t) (blank _)

theorem partial_mono : Monotone (partialInfo ν r) := by
  intro t u le
  apply cmi_right
  rw [pair_unit]
  exact location_refines r (Nat.floor_mono (Scale.resolution_mono le))

theorem grid_bound (j v : ℕ) :
    cmi (independent ν) (words A j) (location r v) (blank _) ≤
      (seen r).pointInfo (bernoulli ν) j := by
  have e : trivialCells A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [cmi,pair_unit,CutOverlaps.Observation.pointInfo,entropyOf,e]
  exact sub_le_sub_left ((seen r).alone_read (bernoulli ν) _ (grid r.core v)) _

theorem partial_le (t : ℝ) :
    partialInfo ν r t ≤ (seen r).pointInfo (bernoulli ν) 1 :=
  grid_bound ν r 1 (precision t)

end DistinctPressure.PacketGain
