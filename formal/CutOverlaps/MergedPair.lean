import CutOverlaps.PrecisionBridge

/-! Merge exactly two words of a fixed length in the terminal
part of each prefix. A binary reading of the point will undo
the merge whenever the two cylinder images are disjoint. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.PairReader
open Cells Components

variable {A : Type*} {a b : ℕ} (u v : Word A a)

def merge (w : Word A a) := if w = v then u else w

theorem cases {x y : Word A a} (eq : merge u v y = merge u v x) :
    y = x ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold merge at eq
  split_ifs at eq <;> grind

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def read : Cells (Path A) :=
  byLabel (fun x => merge u v (block 0 a x))
    (fun w => prefix_measurable (fun z => merge u v z = w))
    (Set.finite_univ.subset (subset_univ _))

def label (b : ℕ) := (words A b).pair (Grid.moved (read u v) b)

theorem joined (b : ℕ) {x y : Path A} :
    y ∈ (words A (b+a)).atPoint x ↔
      block 0 b y = block 0 b x ∧ block b a y = block b a x := by
  rw [Chunk.join_words]
  change block 0 b y = block 0 b x ∧ block 0 a (shift b y) = block 0 a (shift b x) ↔ _
  rw [TestGeometry.shifted,TestGeometry.shifted]

theorem read_iff (b : ℕ) {x y : Path A} :
    y ∈ (label u v b).atPoint x ↔
      block 0 b y = block 0 b x ∧ merge u v (block b a y) = merge u v (block b a x) := by
  change block 0 b y = block 0 b x ∧
    merge u v (block 0 a (shift b y)) = merge u v (block 0 a (shift b x)) ↔ _
  rw [TestGeometry.shifted,TestGeometry.shifted]

theorem forget (b : ℕ) : (words A (b+a)).refines (label u v b) := by
  intro x y hy
  obtain ⟨h,k⟩ := (joined b).mp hy
  exact (read_iff u v b).mpr ⟨h,congrArg _ k⟩

theorem keeps (b : ℕ) : (label u v b).refines (words A b) := fst _ _

theorem alternatives (ne : u ≠ v) {x : Path A} (ends : block b a x = u) :
    let Q := (words A b).atPoint x
    let U := (words A (b+a)).atPoint x
    let V := Q ∩ cylinder b v
    Disjoint U V ∧ U ∪ V ⊆ (label u v b).atPoint x := by
  dsimp only
  constructor
  · apply disjoint_left.mpr
    intro y hy hit
    exact ne (ends.symm.trans (((joined b).mp hy).2.symm.trans hit.2))
  apply union_subset (forget u v b x)
  intro y hy
  refine (read_iff u v b).mpr ⟨hy.1,?_⟩
  rw [show block b a y = v from hy.2,ends]
  simp [merge,ne]

end CutOverlaps.PairReader
