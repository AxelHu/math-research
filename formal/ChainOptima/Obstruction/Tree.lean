import SharpChain.Windows
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-! A countable order with one infinite branch, a terminal point at
each depth, and isolated points testing the admissible coefficients. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain

inductive Node where
  | root
  | spine (n : ℕ)
  | leaf (n : ℕ)
  | test (n : ℕ)
  deriving DecidableEq

open Node

def relates : Node → Node → Prop
  | root, test _ => False
  | root, _ => True
  | spine i, spine j => i ≤ j
  | spine i, leaf j => i ≤ j
  | leaf i, leaf j => i = j
  | test i, test j => i = j
  | _, _ => False

instance : PartialOrder Node where
  le := relates
  le_refl := by intro x; cases x <;> simp [relates]
  le_trans := by
    intro x y z hx hy
    cases x <;> cases y <;> cases z <;> simp [relates] at hx hy ⊢ <;> omega
  le_antisymm := by
    intro x y hx hy
    cases x <;> cases y <;> simp [relates] at hx hy ⊢ <;> omega

instance : MeasurableSpace Node := ⊤

instance : MeasurableSingletonClass Node := ⟨fun _ => trivial⟩

def depth : Node → ℕ
  | root => 0
  | spine i | leaf i | test i => i

def spineSet (n : ℕ) := (Finset.range (n+1)).image spine
def prefixSet (n : ℕ) := insert root (spineSet n)
def branch (n : ℕ) := insert (leaf n) (prefixSet n)
def cover (n : ℕ) := prefixSet n ∪ (Finset.range (n+1)).image leaf ∪
     (Finset.range (n+1)).image test

@[simp] theorem mem_spineSet (n : ℕ) (x : Node) :
    x ∈ spineSet n ↔ ∃ i ≤ n, spine i = x := by
  simp [spineSet,Nat.lt_succ_iff]

theorem in_cover (x : Node) {n : ℕ} (h : depth x ≤ n) : x ∈ cover n := by
  cases x <;> simp [cover,prefixSet,Nat.lt_succ_iff,depth] at h ⊢ <;> assumption

theorem cover_all (T : Finset Node) : ∃ n, T ⊆ cover n :=
  ⟨T.sup depth,fun _ hx => in_cover _ (Finset.le_sup hx)⟩

instance : Countable Node := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n => (cover n).finite_toSet.countable)).mono
  intro x _
  exact Set.mem_iUnion.mpr ⟨depth x,in_cover x le_rfl⟩

theorem prefix_mem (n : ℕ) (x : Node) :
    x ∈ prefixSet n ↔ x ≤ spine n := by
  change x ∈ prefixSet n ↔ relates x (spine n)
  cases x <;> simp [prefixSet,relates]

theorem branch_mem (n : ℕ) (x : Node) : x ∈ branch n ↔ x ≤ leaf n := by
  change x ∈ branch n ↔ relates x (leaf n)
  cases x <;> simp [branch,prefixSet,relates]

theorem branch_linear (n : ℕ) : LinearSet (branch n) := by
  intro x y hx hy
  change relates x y ∨ relates y x
  cases x <;> cases y <;> simp [branch,prefixSet,relates] at hx hy ⊢ <;> omega

theorem branch_card (n : ℕ) : (branch n).card = n+3 := by
  rw [branch,Finset.card_insert_of_notMem (by simp [prefixSet]),
    prefixSet,Finset.card_insert_of_notMem (by simp),spineSet,
    Finset.card_image_of_injective _ (by intro x y h; exact Node.spine.inj h),Finset.card_range]

theorem test_only {i : ℕ} {x : Node} (h : x ≤ test i ∨ test i ≤ x) : x = test i := by
  change relates x (test i) ∨ relates (test i) x at h
  cases x <;> simp [relates] at h ⊢
  omega

theorem leaf_branch {i : ℕ} {x : Node} (h : x ≤ leaf i ∨ leaf i ≤ x) : x ∈ branch i := by
  change relates x (leaf i) ∨ relates (leaf i) x at h
  cases x <;> simp [branch,prefixSet,relates] at h ⊢ <;> omega

theorem prefix_bound (T : Finset Node) (ht : ∀ i, test i ∉ T) (hl : ∀ i, leaf i ∉ T) :
    T ⊆ prefixSet (T.sup depth) := by
  intro x hx
  have he : depth x ≤ T.sup depth := Finset.le_sup hx
  cases x with
  | root => simp [prefixSet]
  | spine n => exact (prefix_mem _ _).mpr he
  | leaf n => exact (hl n hx).elim
  | test n => exact (ht n hx).elim

end ChainOptima.Obstruction
