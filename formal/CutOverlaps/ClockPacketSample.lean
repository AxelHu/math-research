import CutOverlaps.ClockPacketStart
import CutOverlaps.StepTelescoping
import CutOverlaps.CellsKnown
import CutOverlaps.IndexedSignal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components Decision

variable {K : Set unitInterval} (q : Source K) (v : ℕ)

def idx (x : Path q.A) := digit v 0 (q.output x)

theorem idx_known : Indexing (location q.model v) (idx q v) :=
  fun x y => (location_at q.model v x y).mp

abbrev Sample := ↥(Set.range (idx q v))

instance finite_sample : Finite (Sample q v) :=
  (Signal.range_finite (idx_known q v)).to_subtype

def atIndex (x : Path q.A) : Sample q v := ⟨_,Set.mem_range_self x⟩

theorem atIndex_meas : Measurable (atIndex q v) := by
  intro S _
  apply Angles.cells_measurable (location q.model v)
  intro x hx y hy
  have h : atIndex q v y = atIndex q v x := Subtype.ext (idx_known q v x y hy)
  exact (show atIndex q v y ∈ S from h.symm ▸ (show atIndex q v x ∈ S from hx))

def sampleLaw := q.paths.map (atIndex q v)

instance sample_prob : IsProbabilityMeasure (sampleLaw q v) :=
  Measure.isProbabilityMeasure_map (atIndex_meas q v).aemeasurable

def samplePoint (x : Sample q v) := q.output (Classical.choose x.property)

theorem atIndex_spec (x : Sample q v) :
    digit v 0 (samplePoint q v x) = x.val :=
  Classical.choose_spec x.property

theorem sample_same {u : ℕ} (le : u ≤ v) (x : Path q.A) :
    digit u 0 (samplePoint q v (atIndex q v x)) = digit u 0 (q.output x) := by
  have h := (location_at q.model v x (Classical.choose (atIndex q v x).property)).mpr
    (atIndex_spec q v (atIndex q v x))
  exact (location_at q.model u x _).mp (location_refines q.model le x h)

theorem sample_price {u : ℕ} (le : u ≤ v) :
    price (sampleLaw q v) (fun x => digit u 0 (samplePoint q v x)) = pointPrice q u := by
  let L := Dictionary.label (fun x => digit u 0 (samplePoint q v x))
  have r : L.read (atIndex_meas q v) = location q.model u := by
    apply Cells.ext
    intro x
    ext y
    change digit u 0 (samplePoint q v (atIndex q v y)) =
      digit u 0 (samplePoint q v (atIndex q v x)) ↔ _
    rw [sample_same q v le,sample_same q v le]
    exact (location_at q.model u x y).symm
  have h := read_entropy (atIndex_meas q v) q.paths L (blank _)
  have b : (blank (Sample q v)).read (atIndex_meas q v) = blank _ := by
    apply Cells.ext
    intro x
    ext y
    change atIndex q v y ∈ (blank _).atPoint (atIndex q v x) ↔ _
    rw [blank_at,blank_at]
    exact Iff.rfl
  rw [r,b] at h
  exact h.symm

end DistinctPressure.PacketGain.Clock
