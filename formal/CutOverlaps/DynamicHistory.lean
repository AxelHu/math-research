import CutOverlaps.PastResult

/-! The history just before a cut, and selections using a prefix.
The direction space needs no sigma algebra. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset

variable {A ι : Type*} [MeasurableSpace A]

abbrev history (A : Type*) [MeasurableSpace A] (j : ℕ) : MeasurableSpace (Path A) where
  MeasurableSet' S := MeasurableSet S ∧
    ∀ x y : Path A, (∀ i : ℤ, i < j → x i = y i) → (x ∈ S ↔ y ∈ S)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun x y e => not_congr (h.2 x y e)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion (fun i => (h i).1),?_⟩
    intro x y e
    rw [Set.mem_iUnion,Set.mem_iUnion]
    exact exists_congr fun i => (h i).2 x y e

theorem sub (A : Type*) [MeasurableSpace A] (j : ℕ) :
    history A j ≤ (inferInstance : MeasurableSpace (Path A)) := fun _ m => m.1

theorem grows {j k : ℕ} (le : j ≤ k) : history A j ≤ history A k := by
  intro S h
  exact ⟨h.1,fun x y e => h.2 x y (fun i hi => e i (by omega))⟩

variable {a j : ℕ} {S : Set (Path A)}

theorem splice_history (h : MeasurableSet[history A 0] S) (x y : Path A) :
    splice 0 (x,y) ∈ S ↔ x ∈ S :=
  h.2 _ _ (fun i hi => by simp [splice,show i < 0 by omega])

theorem recent (h : MeasurableSet[history A j] S) :
    MeasurableSet[history A 0] (shift (-(j:ℤ)) ⁻¹' S) :=
  ⟨h.1.preimage (measurable_shift _),fun x y e =>
    h.2 _ _ (fun i hi => e (i + -(j:ℤ)) (by omega))⟩

theorem earlier (h : MeasurableSet[history A 0] S) (j : ℕ) :
    MeasurableSet[history A j] (shift j ⁻¹' S) :=
  ⟨h.1.preimage (measurable_shift _),fun x y e =>
    h.2 _ _ (fun i hi => e (i + (j:ℤ)) (by omega))⟩

def hit (W : ι → Word A a → Prop) (u : Word A j → ι) :=
  {x : Path A | W (u (block 0 j x)) (block j a x)}

omit [MeasurableSpace A] in
theorem hit_shift (W : ι → Word A a → Prop) (u : Word A j → ι) (x : Path A) :
    shift (-(j:ℤ)) x ∈ hit W u ↔
      x ∈ prefixEvent (W (u (block 0 j (shift (-(j:ℤ)) x)))) := by
  have eq : block j a (shift (-(j:ℤ)) x) = block 0 a x := by
    funext i
    simp [shift,block,add_comm]
  simp only [hit,prefixEvent,Set.mem_setOf_eq,eq]

variable [MeasurableSingletonClass A] [Fintype A]

omit [Fintype A] in
theorem read (w : Word A j) : MeasurableSet[history A j] (MobiusOverlaps.Cuts.cylinder 0 w) := by
  refine ⟨cylinder_measurable 0 w,?_⟩
  intro x y e
  have eq : block 0 j x = block 0 j y := funext fun i => e _ (by omega)
  simp only [MobiusOverlaps.Cuts.cylinder,Set.mem_setOf_eq,eq]

theorem measurable_hit (W : ι → Word A a → Prop) (u : Word A j → ι) :
    MeasurableSet[history A (j+a)] (hit W u) := by
  constructor
  · have eq : hit W u = ⋃ w : Word A j, MobiusOverlaps.Cuts.cylinder 0 w ∩
        (block j a ⁻¹' {z | W (u w) z}) := by
      ext x
      simp [hit,MobiusOverlaps.Cuts.cylinder]
    rw [eq]
    exact MeasurableSet.iUnion fun w => (cylinder_measurable 0 w).inter
      ((Set.toFinite _).measurableSet.preimage (measurable_block _ _))
  intro x y e
  have h : block 0 j x = block 0 j y := funext fun i => e _ (by omega)
  have k : block j a x = block j a y := funext fun i => e _ (by omega)
  simp only [hit,Set.mem_setOf_eq,h,k]

end CutOverlaps.Dictionary.Past.Dynamic
