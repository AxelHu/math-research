module
public import CommutingLifts.CollisionsPlacement

/-!
# Transport the specified subspaces before forming maps of polynomial modules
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
open Split Regular Motion Bridge Virtual Types

variable {U I : Type u} [Fintype U] [LinearOrder I] {A B D : Labelled I}
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {ρ : Perm U →* Module.End K W} {s n m : ℕ}
attribute [local instance high] regionEq

namespace Placement
variable (P : A.Placement ρ) (Q : B.Placement ρ) (R : D.Placement ρ)


/-- A matrix extension used only as an intermediate construction. -/
structure Extension (P : A.Placement ρ) (Q : B.Placement ρ) where
  M : Matrix (Std B.V) (Std A.V) K
  N : Matrix (Std A.V) (Std B.V) K
  left : N * M = 1
  right : M * N = 1
  acts : ∀ σ : Perm U,
    M * action K (P.e.permCongr σ) = action K (Q.e.permCongr σ) * M
  atRead : ∀ x, M *ᵥ P.read x = Q.read x

def extend [CharZero K] : P.Extension Q := by
  let E := (P.complete Q).choose
  refine ⟨LinearMap.toMatrix' E.fwd,LinearMap.toMatrix' E.inv,?_,?_,?_,?_⟩
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      E.left,Matrix.one_mulVec]
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      E.right,Matrix.one_mulVec]
  · intro σ
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact E.ht σ x
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    exact (P.complete Q).choose_spec x

namespace Extension
variable {P Q R} (F : P.Extension Q) (G : Q.Extension R)

def symm : Q.Extension P where
  M := F.N
  N := F.M
  left := F.right
  right := F.left
  acts σ := inverse_action F.left F.right (F.acts σ)
  atRead x := by rw [← F.atRead,mulVec_mulVec,F.left,Matrix.one_mulVec]

def trans : P.Extension R where
  M := G.M * F.M
  N := F.N * G.N
  left := by rw [Matrix.mul_assoc,← Matrix.mul_assoc G.N,G.left,Matrix.one_mul,F.left]
  right := by rw [Matrix.mul_assoc,← Matrix.mul_assoc F.M,F.right,Matrix.one_mul,G.right]
  acts σ := by rw [Matrix.mul_assoc,F.acts,← Matrix.mul_assoc,G.acts,Matrix.mul_assoc]
  atRead x := by rw [← mulVec_mulVec,F.atRead,G.atRead]

omit [LinearOrder I] [Fintype U] in
theorem ground : Carries F.M (A.origin K) (B.origin K) := by
  intro v hv
  obtain ⟨x,rfl⟩ := P.covers hv
  rw [F.atRead]
  exact Q.within x

omit [Fintype U] in
theorem transfer [CharZero K] {d : Bridge.Edge I} {j : ℕ} (h : P.level d j ≤ Q.level d j) :
    Carries F.M (A.filtration K d j) (B.filtration K d j) := by
  intro v hv
  obtain ⟨x,rfl⟩ := P.covers (inside d j hv)
  rw [F.atRead]
  exact h (show x ∈ P.level d j from hv)

omit [Fintype U] in
theorem flow [CharZero K] (h : ∀ d j, P.level d j ≤ Q.level d j) :
    Flow A B F.M := ⟨F.ground,fun d j => F.transfer (h d j)⟩

omit [Fintype U] in
theorem atBlocks [CharZero K] (c : I → Clr s) (π : Part s)
    (h : ∀ d, joins c π d → ∀ j, P.level d j ≤ Q.level d j) :
    CarriesAt A B F.M c π := ⟨F.ground,fun d hd j => F.transfer (h d hd j)⟩

end Extension
end Placement
end Labelled

end Collisions

end
end CommutingLifts
