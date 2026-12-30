module
public import CommutingLifts.WordBoardsGeneric
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Every specialization has exactly the same graph basis, including equal roots over any ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift
open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
  {d : Bounds (Labels n)} {t : Parents n}

/-- The base-changed free algebra solves the specialized equations.
Thus a putative dependence in the specialized quotient would hold
among the members of a base-changed basis. -/
theorem specialize [IsDomain R] [Algebra R S] {u v : R} (e : u ≠ v)
    (hd : Tight d) (hl : linked n t d) (hc : center d (potential n t)) :
    LinearIndependent S (standard (quad (algebraMap R S u) (algebraMap R S v)) t d) := by
  let A := AlgebraOf (quad u v) t d
  let B := S ⊗[R] A
  let j : A →ₐ[R] B := Algebra.TensorProduct.includeRight
  have eq : j.toRingHom.comp (algebraMap R A) = (algebraMap S B).comp (algebraMap R S) := by
    ext a
    exact (j.commutes a).trans (IsScalarTower.algebraMap_apply R S B a)
  have h := (universal (monic_quad u v) t d).map (S := B) j.toRingHom
  rw [Polynomial.map_map,eq,← Polynomial.map_map, map_quad (algebraMap R S)] at h
  obtain ⟨f,hf,he⟩ := solution (monic_quad _ _) (algebraMap S B) h
  refine pull_independent (RingHom.id S) (fun _ _ h => h) f hf ?_
    ((genericBasis e hd hl hc).baseChange S).linearIndependent
  intro b
  rw [he, Module.Basis.baseChange_apply, generic_apply, good, ← term_map]
  rfl

theorem independent (u v : S) (hd : Tight d) (hl : linked n t d)
    (hc : center d (potential n t)) :
    LinearIndependent S (standard (quad u v) t d) := by
  let f : ℤ[X][X] →+* S := eval₂RingHom (eval₂RingHom (Int.castRingHom S) v) u
  let _ := f.toAlgebra
  have hu : algebraMap ℤ[X][X] S X = u := eval₂_X _ _
  have hv : algebraMap ℤ[X][X] S (C X) = v := (eval₂_C _ _).trans (eval₂_X _ _)
  have e := specialize (S := S) (X_ne_C (X : ℤ[X])) hd hl hc
  rw [hu,hv] at e
  exact e

/-- This is a basis of the quotient by the original monic remainders,
not just of an image on the reduced height set. -/
def collisionBasis (u v : S) (hd : Tight d) (hl : linked n t d)
    (hc : center d (potential n t)) :
    Module.Basis (Index n (width d)) S (AlgebraOf (quad u v) t d) :=
  Module.Basis.mk (independent u v hd hl hc) (by
    nontriviality S
    exact (spans (monic_quad u v) (degree_quad u v) hd hc).ge)

theorem collision_apply (u v : S) (hd : Tight d) (hl : linked n t d)
    (hc : center d (potential n t)) (b : Index n (width d)) :
    collisionBasis u v hd hl hc b = term n (edgeValue (quad u v) t d) b.val := by
  rw [collisionBasis, Module.Basis.mk_apply]
  rfl

theorem collision_rank [IsDomain S] (u v : S) (hd : Tight d) (hl : linked n t d)
    (hc : center d (potential n t)) :
    Module.finrank S (AlgebraOf (quad u v) t d) = Nat.card (Board n d) := by
  rw [Module.finrank_eq_nat_card_basis (collisionBasis u v hd hl hc)]
  exact Nat.card_congr (heightIndex n t d hd hc).symm

end WordBoards

end
end CommutingLifts
