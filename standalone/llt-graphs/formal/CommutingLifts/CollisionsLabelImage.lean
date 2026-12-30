module
public import CommutingLifts.CollisionsPass

/-!
# The separated image and the root divisibility under any label permutation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


open MvPolynomial Filtered Reindex

/-- Move between two internal orders via the common names. -/
def relabel := A.name.symm.trans B.name

omit [Fintype I] [LinearOrder I] in
theorem name_relabel (i : I) : A.relabel B (A.name i) = B.name i := by simp [relabel]

omit [Fintype I] [LinearOrder I] in
theorem trans_relabel (i : A.T) : B.relabel D (A.relabel B i) = A.relabel D i := by
  simp [relabel]

omit [Fintype I] in
theorem root_dvd (K : Type*) [Field K] (d : Edge I) :
    delta K (B.edge d) ∣ rename (A.relabel B) (delta K (A.edge d)) := by
  rcases A.edge_order d with ha|ha <;> rcases B.edge_order d with hb|hb <;>
    simp only [delta,ha,hb,map_sub,rename_X,name_relabel] <;>
    first | exact dvd_refl _ | exact ⟨-1,by ring⟩

def sample (K : Type*) [Field K] (i : A.T) := ((Fintype.equivFin A.T i).val : K)

omit [Fintype I] [LinearOrder I] in
theorem injective_sample (K : Type*) [Field K] [CharZero K] : Function.Injective (A.sample K) := by
  intro i j h
  exact (Fintype.equivFin A.T).injective (Fin.ext (Nat.cast_injective (R := K) h))

abbrev origin (K : Type*) [Field K] := ground A.fresh (A.sample K)

abbrev filtration (K : Type*) [Field K] (d : Edge I) :=
  flag A.fresh (standard A.V) K (A.edge d)

abbrev ambient (K : Type*) [Field K] (π : Part (Fintype.card A.T)) :=
  space A.fresh (standard A.V) K π

abbrev paired (K : Type*) [Field K] (d : Edge I) :=
  A.ambient K (onePair A.fresh.c (A.edge d))

def scalarBase (K : Type*) [Field K] :=
  (A.fresh.whole (standard A.V) K ⊥).map (eval (A.sample K))

omit [Fintype I] [LinearOrder I] in
theorem origin_eq : A.origin K = (A.scalarBase K).mulVecLin.range :=
  bot_range A.fresh _ (separate_inj A.base) _ _

omit [Fintype I] [LinearOrder I] in
theorem ambient_bot :
    A.ambient K ⊥ = ((A.scalarBase K).map (MvPolynomial.C : K →+* MvPolynomial A.T K)).mulVecLin.range := by
  rw [scalarBase,constant_frame _ _ (separate_inj A.base)]
  exact space_bot _ _

omit [Fintype I] [LinearOrder I] in
theorem include_constant {v : Std A.V → K} (h : v ∈ A.origin K) :
    MvPolynomial.C ∘ v ∈ A.ambient K ⊥ := by
  rw [ambient_bot]
  rw [origin_eq] at h
  obtain ⟨u,rfl⟩ := h
  refine ⟨MvPolynomial.C ∘ u,?_⟩
  exact (funext (MvPolynomial.C.map_mulVec (A.scalarBase K) u)).symm

end Labelled

end Collisions

end
end CommutingLifts
