module
public import CommutingLifts.GraphicCutsSpecialize
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Realizing a depth matrix by explicit finite paths, with the singleton count
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq E] {B : Square V}

def node (B : Square V) (i : V) (s : ℕ) : ℕ × Set V :=
  (s, {j | s ≤ B i j})

def path (B : Square V) (i : V) : Finset (ℕ × Set V) :=
  (Icc 1 (B i i)).image (node B i)

structure Paths (B : Square V) (P : V → Finset E) : Prop where
  joint : ∀ i j, #(P i ∩ P j) = B i j
  ordered : ∀ i j k, B i j ≤ B i k → P i ∩ P j ⊆ P k

theorem Tree.agree (h : Tree B) {s : ℕ} {i j : V} (e : s ≤ B i j) :
    node B i s = node B j s := by
  unfold node
  congr 1
  ext k
  change s ≤ B i k ↔ s ≤ B j k
  constructor
  · intro h'
    exact (le_min (e.trans_eq (h.symm i j)) h').trans (h.fork _ _ _)
  · intro h'
    exact (le_min e h').trans (h.fork _ _ _)

theorem Tree.joint (h : Tree B) (i j : V) :
    path B i ∩ path B j = (Icc 1 (B i j)).image (node B i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hi,hj⟩ := mem_inter.mp hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,he⟩ := mem_image.mp hj
    have eq : t = s := congrArg Prod.fst he
    subst t
    have hj' : j ∈ (node B j s).2 := (mem_Icc.mp ht).2
    rw [he] at hj'
    exact mem_image.mpr ⟨s, mem_Icc.mpr ⟨(mem_Icc.mp hs).1, hj'⟩, rfl⟩
  · intro hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hl⟩ := mem_Icc.mp hs
    exact mem_inter.mpr
      ⟨mem_image.mpr ⟨s,mem_Icc.mpr ⟨hp,hl.trans (h.left i j)⟩,rfl⟩,
       mem_image.mpr ⟨s,mem_Icc.mpr ⟨hp,hl.trans (h.right i j)⟩,(h.agree hl).symm⟩⟩

theorem Tree.paths (h : Tree B) : Paths B (path B) := by
  constructor
  · intro i j
    rw [h.joint i j]
    rw [card_image_of_injective]
    · simp
    · intro a b e
      exact congrArg Prod.fst e
  · intro i j k hij z hz
    rw [h.joint i j] at hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hl⟩ := mem_Icc.mp hs
    refine mem_image.mpr ⟨s, mem_Icc.mpr ⟨hp,(hl.trans hij).trans (h.right i k)⟩, ?_⟩
    exact (h.agree (hl.trans hij)).symm

theorem Paths.depth {P : V → Finset E} (h : Paths B P) (i : V) :
    #(P i) = B i i := by simpa using h.joint i i

variable [Fintype V]

def active (P : V → Finset E) : Finset E := univ.biUnion P

def previous (P : Option V → Finset E) : V → Finset E := fun i => P (some i)

theorem active_mem {P : V → Finset E} {e : E} : e ∈ active P ↔ ∃ i, e ∈ P i := by
  simp [active]

theorem on_path (P : V → Finset E) (i : V) : P i ⊆ active P :=
  fun _ h => active_mem.mpr ⟨i,h⟩

variable {A : Square (Option V)} {P : Option V → Finset E}

omit [Fintype V] in
theorem Paths.previous (h : Paths A P) : Paths (rest A) (previous P) :=
  ⟨fun i j => h.joint (some i) (some j),
    fun i j k => h.ordered (some i) (some j) (some k)⟩

theorem erase_new (P : Option V → Finset E) :
    active P \ active (previous P) = P none \ active (previous P) := by
  ext e
  simp only [mem_sdiff, active_mem]
  constructor
  · rintro ⟨⟨_|i,h⟩,hn⟩
    · exact ⟨h,hn⟩
    · exact (hn ⟨i,h⟩).elim
  · rintro ⟨h,hn⟩
    exact ⟨⟨none, h⟩,hn⟩

theorem singleton_count (h : Paths A P) {a k : ℕ} (g : Top A a k) :
    #(active P \ active (previous P)) = k := by
  obtain ⟨p,hp⟩ := g.witness
  have he : P none ∩ active (previous P) = P none ∩ P (some p) := by
    ext e
    simp only [mem_inter, active_mem]
    constructor
    · rintro ⟨h₀,⟨i,hi⟩⟩
      exact ⟨h₀, h.ordered none (some i) (some p) ((g.upper i).trans_eq hp.symm)
        (mem_inter.mpr ⟨h₀,hi⟩)⟩
    · rintro ⟨h₀,hi⟩
      exact ⟨h₀,p,hi⟩
  rw [erase_new]
  have hc := card_sdiff_add_card_inter (P none) (active (previous P))
  rw [he, h.joint, hp, h.depth, g.height] at hc
  omega

end GraphicCuts

end
end CommutingLifts
