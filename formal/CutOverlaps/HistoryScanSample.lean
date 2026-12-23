import CutOverlaps.HistoryScanTerminal

/-! A finite sample space for each observed scale. It
recovers both coordinates at every coarser scale. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

open Step.Plane Decision
variable (v : ℕ)

def offset : ℂ := ⟨q.offset p, q.offset p⟩

def shifted (x : Path q.R) := q.point φ x + offset q p

def idx (x : Path q.R) := pairDigit v (shifted q p x)

theorem sample_grid (x y : Path q.R) :
    y ∈ (q.location p v).atPoint x ↔
      pairDigit v (shifted q p y) = pairDigit v (shifted q p x) := by
  simp only [q.grid p,pairDigit,shifted,offset,Complex.add_re,Complex.add_im,
    Prod.mk.injEq,digit,add_zero]

theorem idx_known : Indexing (q.location p v) (idx q p v) :=
  fun x y => (sample_grid q p v x y).mp

abbrev Sample := ↥(Set.range (idx q p v))

instance finite_sample : Finite (Sample q p v) :=
  (Signal.range_finite (idx_known q p v)).to_subtype

def atIndex (x : Path q.R) : Sample q p v := ⟨_,Set.mem_range_self x⟩

theorem atIndex_meas : Measurable (atIndex q p v) := by
  intro S _
  apply Angles.cells_measurable (q.location p v)
  intro x hx y hy
  have h : atIndex q p v y = atIndex q p v x := Subtype.ext (idx_known q p v x y hy)
  exact (show atIndex q p v y ∈ S from h.symm ▸ (show atIndex q p v x ∈ S from hx))

def sampleLaw := q.paths.map (atIndex q p v)

instance sample_prob : IsProbabilityMeasure (sampleLaw q p v) :=
  Measure.isProbabilityMeasure_map (atIndex_meas q p v).aemeasurable

def samplePoint (x : Sample q p v) := shifted q p (Classical.choose x.property)

theorem atIndex_spec (x : Sample q p v) :
    pairDigit v (samplePoint q p v x) = x.val :=
  Classical.choose_spec x.property

theorem sample_same {u : ℕ} (le : u ≤ v) (x : Path q.R) :
    pairDigit u (samplePoint q p v (atIndex q p v x)) = pairDigit u (shifted q p x) := by
  have h := (sample_grid q p v x (Classical.choose (atIndex q p v x).property)).mpr
    (atIndex_spec q p v (atIndex q p v x))
  exact (sample_grid q p u x _).mp (q.nested p le x h)

theorem sample_price {u : ℕ} (le : u ≤ v) :
    Dictionary.price (sampleLaw q p v) (fun x => pairDigit u (samplePoint q p v x)) = pointPrice q p u := by
  let L := Dictionary.label (fun x => pairDigit u (samplePoint q p v x))
  have r : L.read (atIndex_meas q p v) = q.location p u := by
    apply Cells.ext
    intro x
    ext y
    change pairDigit u (samplePoint q p v (atIndex q p v y)) =
      pairDigit u (samplePoint q p v (atIndex q p v x)) ↔ _
    rw [sample_same q p v le,sample_same q p v le]
    exact (sample_grid q p u x y).symm
  have h := read_entropy (atIndex_meas q p v) q.paths L (blank _)
  have b : (blank (Sample q p v)).read (atIndex_meas q p v) = blank _ := by
    apply Cells.ext
    intro x
    ext y
    change atIndex q p v y ∈ (blank _).atPoint (atIndex q p v x) ↔ _
    rw [blank_at,blank_at]
    exact Iff.rfl
  rw [r,b] at h
  exact h.symm


end CutOverlaps.History.Sets.Scan
