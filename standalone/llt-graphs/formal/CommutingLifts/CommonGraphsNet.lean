module
public import CommutingLifts.CommonGraphsProfile
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

/-!
# Finite vertex restrictions, covers and maximal matchings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

/-- An undirected simple graph. We always specify the finite set on
which an observation is made, including its isolated vertices. -/
structure Net (V : Type) where
  Adj : V → V → Prop
  flip : ∀ {x y}, Adj x y → Adj y x
  ne : ∀ {x y}, Adj x y → x ≠ y

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] (G : Net V)
variable {s t : Finset V} {u v w : V} {k : ℕ}

omit [LinearOrder V] in
theorem irrefl (x : V) : ¬ G.Adj x x := fun h => G.ne h rfl
omit [LinearOrder V] in
theorem swap : G.Adj u v ↔ G.Adj v u := ⟨G.flip,G.flip⟩

/-- Here and below a matching is extended by deleting both ends. -/
def drop (s : Finset V) (u v : V) := s \ {u,v}

@[simp] theorem in_drop : w ∈ drop s u v ↔ w ∈ s ∧ w ≠ u ∧ w ≠ v := by
  simp [drop]

theorem drop_sub : drop s u v ⊆ s := sdiff_subset
theorem drop_symm : drop s u v = drop s v u := by ext; simp [and_comm]

structure Link (s : Finset V) (u v : V) : Prop where
  left : u ∈ s
  right : v ∈ s
  edge : G.Adj u v

variable {G}

omit [LinearOrder V] in
theorem Link.symm (h : G.Link s u v) : G.Link s v u := ⟨h.right,h.left,G.flip h.edge⟩
omit [LinearOrder V] in
theorem Link.ne (h : G.Link s u v) : u ≠ v := G.ne h.edge
omit [LinearOrder V] in
theorem Link.mono (h : G.Link s u v) (ht : s ⊆ t) : G.Link t u v :=
  ⟨ht h.left,ht h.right,h.edge⟩

theorem Link.drop_card (h : G.Link s u v) :
    (drop s u v).card + 2 = s.card := by
  have hsub : ({u,v} : Finset V) ⊆ s := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact h.left
    rw [mem_singleton] at hx;exact hx.symm ▸ h.right
  rw [drop,card_sdiff_of_subset hsub,card_pair h.ne,Nat.sub_add_cancel]
  simpa [h.ne] using card_le_card hsub

variable (G)

def Clean (s : Finset V) : Prop := ∀ ⦃u v⦄, ¬ G.Link s u v
def TriangleFree (s : Finset V) : Prop :=
  ∀ ⦃x y z⦄, G.Link s x y → G.Link s y z → ¬ G.Link s z x

/-- Every maximal matching has the indicated size. -/
def Rank (s : Finset V) : ℕ → Prop
  | 0 => G.Clean s
  | k+1 => (∃ u v, G.Link s u v) ∧
    ∀ ⦃u v⦄, G.Link s u v → Rank (drop s u v) k

def Cover (s t : Finset V) : Prop :=
  ∀ ⦃u v⦄, G.Link s u v → u ∈ t ∨ v ∈ t

structure Basis (s t : Finset V) : Prop where
  sub : t ⊆ s
  cover : G.Cover s t
  clean : G.Clean t

def nb (s : Finset V) (x : V) := s.filter (G.Adj x)
def degree (s : Finset V) (x : V) := (G.nb s x).card

omit [LinearOrder V] in
@[simp] theorem mem_nb : v ∈ G.nb s u ↔ v ∈ s ∧ G.Adj u v := mem_filter
omit [LinearOrder V] in
@[simp] theorem not_nb (s : Finset V) (u : V) : u ∉ G.nb s u :=
  fun h => G.irrefl _ (G.mem_nb.mp h).2

omit [LinearOrder V] in
theorem nb_sub : G.nb s u ⊆ s := filter_subset _ _

variable {G}

omit [LinearOrder V] in
theorem TriangleFree.sub (h : G.TriangleFree s) (ht : t ⊆ s) : G.TriangleFree t :=
  fun _ _ _ a b c => h (a.mono ht) (b.mono ht) (c.mono ht)

theorem Rank.edge (h : G.Rank s (k+1)) : ∃ u v, G.Link s u v := by
  rw [Rank] at h; exact h.1

theorem Rank.after (h : G.Rank s (k+1)) (e : G.Link s u v) :
    G.Rank (drop s u v) k := by
  rw [Rank] at h; exact h.2 e

omit [LinearOrder V] in
theorem Basis.outside (h : G.Basis s t) (hu : u ∈ t) (hv : v ∈ G.nb s u) :
    v ∉ t := fun ht => h.clean ⟨hu,ht,(G.mem_nb.mp hv).2⟩

omit [LinearOrder V] in
theorem Basis.nonempty (h : G.Basis s t) (e : G.Link s u v) : t.Nonempty := by
  rcases h.cover e with p|p
  · exact ⟨_,p⟩
  exact ⟨_,p⟩

theorem Cover.restrict (h : G.Cover s t) (u v : V) :
    G.Cover (drop s u v) (drop t u v) := by
  intro x y he
  have hx := in_drop.mp he.left
  have hy := in_drop.mp he.right
  rcases h (he.mono drop_sub) with a|a
  · exact Or.inl (in_drop.mpr ⟨a,hx.2⟩)
  exact Or.inr (in_drop.mpr ⟨a,hy.2⟩)

end Net

end CommonGraphs

end
end CommutingLifts
