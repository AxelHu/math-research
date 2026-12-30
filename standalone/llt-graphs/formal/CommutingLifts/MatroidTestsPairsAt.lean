module
public import CommutingLifts.MatroidTestsToggles
public import CommutingLifts.MatroidTestsJoin

/-!
# Two-box witnesses with a fixed order and one cell of every color
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Toggles Cube Cube.Vertex

/-- One isolated cell per color, in addition to the test pairs.
Only the second box of a pair will ever change its content. -/
abbrev Pieces (s : ℕ) (I : Type*) := Clr s ⊕ (I × Bool)

structure PairsAt {s : ℕ} (o : OrderCode s) (I : Type*) where
  a : I → Clr s
  b : I → Clr s
  ordered : ∀ i, o (a i) < o (b i)

namespace PairsAt

variable {n s : ℕ} {I : Type*} [Fintype I] {o : OrderCode s}
    (L : PairsAt o I) (f : Fin n → I)

def edge (i : I) := s(L.a i,L.b i)

def live (u : Vertex n) (i : I) := ∀ j, f j = i → active u j

def core (u : Vertex n) : Rooks s (I × Bool) where
  tag v := if v.2 then L.b v.1 else L.a v.1
  level v := (Fintype.equivFin I v.1).val
  bit v := if v.2 = true ∧ ¬live f u v.1 then 1 else 0
  unique := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ht hl
    have he := (Fintype.equivFin I).injective (Fin.ext hl)
    change i = j at he
    subst j
    have hn := ne_of_apply_ne o (L.ordered i).ne
    cases x <;> cases y <;> simp [hn, Ne.symm hn] at ht ⊢

def strip (u : Vertex n) : Rooks s (Pieces s I) :=
  (Rooks.fillers o (Function.Embedding.refl _)).join (L.core f u)

theorem onto (u : Vertex n) : Function.Surjective (L.strip f u).tag :=
  fun i => ⟨.inl i,rfl⟩

theorem canonical (i : I) (b : Bool) (u : Vertex n) :
    (L.core f u).bit (i,b) = if b = true ∧ ¬live f u i then 1 else 0 := rfl

theorem arrow (u : Vertex n) (i j : I) (b c : Bool) :
    ((L.core f u).level (i,b) = (L.core f u).level (j,c) ∧
      (L.core f u).before o (i,b) (j,c)) ↔
      i = j ∧ b = false ∧ c = true ∧ live f u i := by
  by_cases h : i = j
  · subst j
    have e := L.ordered i
    cases b <;> cases c <;> by_cases hl : live f u i <;>
      simp [Rooks.before,core,e,e.asymm,hl]
  have hl : (Fintype.equivFin I i).val ≠ (Fintype.equivFin I j).val :=
    fun he => h ((Fintype.equivFin I).injective (Fin.ext he))
  exact iff_of_false (fun k => hl k.1) (fun k => h k.1)

end PairsAt

end MatroidTests

end
end CommutingLifts
