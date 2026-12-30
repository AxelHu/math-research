module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Prefix depths for laminar monomials and tight connectedness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

/-- The labels can share any number of initial edges. B i i is the depth
of label i, and B i j is the depth of the branching point. -/
abbrev Square (V : Type*) := V → V → ℕ

variable {V : Type*}

def Sym (B : Square V) : Prop := ∀ i j, B i j = B j i

structure Tree (B : Square V) : Prop where
  symm : Sym B
  fork : ∀ i j k, min (B i j) (B j k) ≤ B i k

def distance (B : Square V) (i j : V) : ℕ := B i i + B j j - 2 * B i j

def Fits (B L : Square V) : Prop := ∀ i j, distance B i j ≤ L i j

/-- At any positive level, requiring equality across tight pairs inside
a cluster forces equality across that entire cluster. We test connectivity
by two-colourings, without a choice of spanning tree. -/
def Linked (B L : Square V) : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ f : V → Prop,
    (∀ i j, s ≤ B i j → distance B i j = L i j → (f i ↔ f j)) →
    ∀ i j, s ≤ B i j → (f i ↔ f j)

structure Normal (B L : Square V) : Prop extends Tree B where
  fits : Fits B L
  linked : Linked B L

variable {B L : Square V}

theorem Tree.left (h : Tree B) (i j : V) : B i j ≤ B i i := by
  have h' := h.fork i j i
  rw [h.symm j i, min_self] at h'
  exact h'

theorem Tree.right (h : Tree B) (i j : V) : B i j ≤ B j j := by
  rw [h.symm i j]
  exact h.left j i

theorem Tree.add (h : Tree B) (i j : V) :
    distance B i j + 2 * B i j = B i i + B j j := by
  unfold distance
  have := h.left i j
  have := h.right i j
  omega

theorem Tree.swap (h : Tree B) (i j : V) : distance B i j = distance B j i := by
  simp only [distance, h.symm i j, add_comm]

/-- Maximal overlap with p determines all the mixed entries. -/
theorem Tree.mixed (h : Tree B) (v p q : V) (hp : B v q ≤ B v p) :
    B v q = min (B v p) (B p q) := by
  have h₁ := h.fork p v q
  rw [h.symm p v] at h₁
  have h₂ := h.fork v p q
  omega

def rest (A : Square (Option V)) : Square V := fun i j => A (some i) (some j)

def project (L : Square (Option V)) (k : ℕ) : Square V :=
  fun i j => min (rest L i j) (L none (some i) + L none (some j) - 2*k)

def legal (L : Square (Option V)) (k : ℕ) : Prop :=
  ∀ i, k ≤ L none (some i)

theorem Sym.project {A : Square (Option V)} (h : Sym A) (k : ℕ) :
    Sym (project A k) := by
  intro i j
  simp only [GraphicCuts.project, rest, h (some i) (some j), add_comm]

theorem Tree.rest {A : Square (Option V)} (h : Tree A) : Tree (rest A) :=
  ⟨fun i j => h.symm (some i) (some j), fun i j k => h.fork (some i) (some j) (some k)⟩

variable {A C : Square (Option V)} {a k : ℕ}

structure Top (A : Square (Option V)) (a k : ℕ) : Prop where
  height : A none none = a + k
  upper : ∀ i, A none (some i) ≤ a
  witness : ∃ i, A none (some i) = a

theorem Top.legal (h : Top A a k) (t : Tree A) (b : Fits A C) : legal C k := by
  intro i
  have := t.add none (some i)
  have := t.right none (some i)
  have := h.height
  have := h.upper i
  have := b none (some i)
  omega

theorem Top.bound (h : Top A a k) (t : Tree A) (i j : V) :
    distance (rest A) i j + 2*k ≤ distance A none (some i) + distance A none (some j) := by
  change distance A (some i) (some j) + 2*k ≤ _
  have := t.add none (some i)
  have := t.add none (some j)
  have := t.add (some i) (some j)
  have := h.height
  have := h.upper i
  have := h.upper j
  have h' := t.fork (some i) none (some j)
  rw [t.symm (some i) none] at h'
  omega

theorem Top.fits (h : Top A a k) (t : Tree A) (b : Fits A C) :
    Fits (rest A) (project C k) := by
  intro i j
  refine le_min ?_ ?_
  · exact b (some i) (some j)
  have := b none (some i)
  have := b none (some j)
  have := h.bound t i j
  omega

/-- If the new shortcut is tight, each half is tight and the path
passes through the attachment point. -/
theorem Top.shortcut (h : Top A a k) (t : Tree A) (b : Fits A C)
    {i j : V} (he : distance (rest A) i j = C none (some i) + C none (some j) - 2*k) :
    distance A none (some i) = C none (some i) ∧
    distance A none (some j) = C none (some j) ∧
    rest A i j ≤ A none (some i) ∧ rest A i j ≤ A none (some j) := by
  have := b none (some i)
  have := b none (some j)
  have := h.legal t b i
  have := h.legal t b j
  have := h.bound t i j
  have := t.add none (some i)
  have := t.add none (some j)
  have hh := t.rest.add i j
  have := h.height
  have := h.upper i
  have := h.upper j
  simp only [rest] at hh ⊢
  omega

end GraphicCuts

end
end CommutingLifts
