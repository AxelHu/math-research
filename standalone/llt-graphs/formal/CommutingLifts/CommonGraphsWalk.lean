module
public import CommutingLifts.CommonGraphsCover

/-!
# Obtaining an odd closed walk from a failed two-colouring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical
variable {V : Type} {G : Net V} {s : Finset V} {x y z : V} {m n : ℕ}

def Walk (G : Net V) (s : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i < n, G.Link s (f i) (f (i+1))

theorem walk_zero (G : Net V) (s : Finset V) (x : V) : G.Walk s x x 0 :=
  ⟨fun _ => x,rfl,rfl,by simp⟩

theorem Link.walk (e : G.Link s x y) : G.Walk s x y 1 := by
  refine ⟨fun i => if i = 0 then x else y,rfl,rfl,?_⟩
  intro i h
  obtain rfl : i = 0 := by omega
  exact e

theorem Walk.reverse (h : G.Walk s x y n) : G.Walk s y x n := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  refine ⟨fun i => f (n-i),by simp,by simp,?_⟩
  intro i hi
  have he := (hf (n-(i+1)) (by omega)).symm
  rwa [show n-(i+1)+1=n-i by omega] at he

theorem Walk.append (h : G.Walk s x y m) (k : G.Walk s y z n) :
    G.Walk s x z (m+n) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  obtain ⟨g,hg,rfl,hg'⟩ := k
  let p (i : ℕ) := if i < m then f i else g (i-m)
  have left (i : ℕ) (hi : i ≤ m) : p i = f i := by
    rcases hi.eq_or_lt with rfl|l
    · simp [p,hg]
    simp [p,l]
  refine ⟨p,left 0 (Nat.zero_le _),by simp [p],?_⟩
  intro i hi
  by_cases he : i < m
  · rw [left i he.le,left (i+1) he]
    exact hf _ he
  simp only [p,ite_eq_right he,ite_eq_right (show ¬i+1 < m by omega),
    show i+1-m=i-m+1 by omega]
  exact hg' _ (by omega)

def Component (G : Net V) (s : Finset V) (x : V) : Set V :=
  {z | ∃ n, G.Walk s x z n}

theorem component_eq (e : G.Link s x y) : G.Component s x = G.Component s y := by
  ext z
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,e.symm.walk.append h⟩
  rintro ⟨n,h⟩
  exact ⟨_,e.walk.append h⟩

def origin (G : Net V) (s : Finset V) (x : V) :=
  Classical.choose (show ∃ z, z ∈ G.Component s x from ⟨x,0,walk_zero G s x⟩)

theorem origin_near (G : Net V) (s : Finset V) (x : V) :
    ∃ n, G.Walk s x (G.origin s x) n :=
  Classical.choose_spec (show ∃ z, z ∈ G.Component s x from ⟨x,0,walk_zero G s x⟩)

theorem same_origin (e : G.Link s x y) : G.origin s x = G.origin s y := by
  let pick := fun a : Set V => fun h : a.Nonempty => h.choose
  have h : ∀ (a b : Set V) (ha : a.Nonempty) (hb : b.Nonempty),
      a = b → pick a ha = pick b hb := by rintro _ _ _ _ rfl; rfl
  exact h (G.Component s x) (G.Component s y) ⟨x,0,walk_zero G s x⟩ ⟨y,0,walk_zero G s y⟩ (component_eq e)

def OddClosed (G : Net V) (s : Finset V) (n : ℕ) : Prop :=
  n%2 = 1 ∧ ∃ x, G.Walk s x x n

theorem odd_or_coloured (G : Net V) (s : Finset V) :
    (∃ n, G.OddClosed s n) ∨ ∃ c, G.Colour s c := by
  by_cases odd : ∃ n, G.OddClosed s n
  · exact Or.inl odd
  choose r hr using G.origin_near s
  right
  refine ⟨fun x => decide (r x%2=0),?_⟩
  intro x y e he
  have h := hr y
  rw [← same_origin e] at h
  have p := (e.walk.append h).append (hr x).reverse
  simp only [decide_eq_decide] at he
  exact odd ⟨_,by omega,_,p⟩

end Net

end CommonGraphs

end
end CommutingLifts
