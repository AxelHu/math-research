module
public import CommutingLifts.MatroidTestsFlats
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Sym.Sym2

/-!
# Graphic flats on the complete graph as sets of unordered pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

/-- A pair with equal entries is outside the ground set. This convention
also permits different input diagrams to carry the same color. -/
abbrev Edge (s : ℕ) := Sym2 (Clr s)

variable {s d : ℕ}

def edges (p : Part s) : Set (Edge s) :=
  {e | Sym2.lift ⟨fun i j => i ≠ j ∧ p i j, fun _ _ =>
    propext (and_congr ne_comm ⟨p.symm,p.symm⟩)⟩ e}

theorem edge_mem (p : Part s) (i j) : s(i,j) ∈ edges p ↔ i ≠ j ∧ p i j := Iff.rfl

theorem edges_le {p q : Part s} : edges p ⊆ edges q ↔ p ≤ q := by
  constructor
  · intro h i j he
    by_cases hij : i = j
    · exact hij ▸ q.refl _
    exact ((edge_mem q i j).mp (h ((edge_mem p i j).mpr ⟨hij,he⟩))).2
  · intro h e
    induction e using Sym2.inductionOn with
    | mk i j =>
      rw [edge_mem,edge_mem]
      exact fun he => ⟨he.1,h he.2⟩

theorem edges_inj : Function.Injective (edges (s := s)) :=
  fun _ _ h => le_antisymm (edges_le.mp h.le) (edges_le.mp h.ge)

theorem edges_meet (p q : Part s) : edges (p ⊓ q) = edges p ∩ edges q := by
  ext e
  induction e using Sym2.inductionOn with
  | mk i j =>
    change i ≠ j ∧ p i j ∧ q i j ↔ (i ≠ j ∧ p i j) ∧ i ≠ j ∧ q i j
    tauto

theorem edges_bot : edges (⊥ : Part s) = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | mk i j =>
    change i ≠ j ∧ i = j ↔ False
    tauto

/-- A mathlib matroid of prescribed rank on the complete graph. -/
structure OnPairs (s d : ℕ) where
  M : Matroid (Edge s)
  ground : M.E = edges ⊤
  rank : M.eRank = d

/-- Exactly the quotient condition that every flat be a union of cliques. -/
structure Graphic (s d : ℕ) extends OnPairs s d where
  clique : ∀ B, M.IsFlat B → ∃ p, edges p = B

namespace OnPairs

variable (A : OnPairs s d)

theorem inside (p : Part s) : edges p ⊆ A.M.E :=
  A.ground.symm ▸ (edges_le.mpr (le_top : p ≤ ⊤))

theorem reaches (p : Part s) :
    A.M.closure (edges p) = A.M.E ↔ ∃ B, A.M.IsBase B ∧ B ⊆ edges p := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := A.M.exists_isBasis _ (A.inside p)
    exact ⟨B,Matroid.isBase_iff_indep_closure_eq.mpr
      ⟨hB.indep, hB.closure_eq_closure.trans h⟩,hB.subset⟩
  · rintro ⟨B,hB,hsub⟩
    have ht := A.M.closure_mono hsub
    rw [hB.closure_eq] at ht
    exact Matroid.ground_subset_closure_iff.mp ht

end OnPairs

end MatroidTests

end
end CommutingLifts
