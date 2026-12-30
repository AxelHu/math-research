module
public import CommutingLifts.MatroidTestsKernel

/-!
# An equivariant inclusion between joint kernels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Equiv Matrix Coordinate Stock Restrictions Cube Cube.Vertex
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Collisions.Motion.Arrow Collisions.Staircase Collisions.Forest
attribute [local instance high] Collisions.Split.regionEq

namespace Changes

variable {s d n h : ℕ} {I U : Type u} [LinearOrder I] {K : Type*} [Field K]
    {A : Vertex n → Labelled I} (M : Board A K) (c : I → Clr s)
    (S : Slice K s d) (B C : Graphic s d) {T : Groups s n}

open Alternant Polynomial

variable (k : ℕ) (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)

def includeAt (hw : ∀ J, C.M.IsBase J → B.M.IsBase J) :
    (quotient M c S C k).Family (quotient M c S B k) :=
  fun u => B.family.includeH S ((A u).setting c) C.family k (B.stronger C hw) (standard _)

theorem compatible : Box.Compatible (includeAt M c S B C k hw) :=
  fun e x => Move.transfer S c B.family C.family (M.forward e) k (B.stronger C hw) x

def includeStart : Start (quotient M c S C k) →ₗ[K] Start (quotient M c S B k) :=
  (Box.pointwise (includeAt M c S B C k hw)).restrict fun x hx =>
    ⟨by rw [Box.project_maps,hx.1],
      by rw [Box.natural (compatible M c S B C k hw),hx.2,map_zero]⟩

theorem injective : Function.Injective (includeStart M c S B C k hw) := by
  intro x y he
  refine Subtype.ext (funext fun u => ?_)
  exact B.family.include_injective S ((A u).setting c) C.family k (B.stronger C hw)
    (standard _) (congrFun (congrArg Subtype.val he) u)

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U] {m : ℕ}
include Z

omit [CharZero K] [Fintype U] in
theorem equivariant : includeStart M c S B C k hw ∈ Virtual.hom
    (representation c S C Z k).start (representation c S B Z k).start := by
  intro g x
  refine Subtype.ext (funext fun u => ?_)
  exact (B.family.equivariance S ((A u).setting c) C.family k (B.stronger C hw)
    ((Z.e u).permCongr g) (x.val u)).symm

include S hw in
theorem coefficient_le (hi : T.Independent C) (hl : Local M c T)
    (a : Fin m → ℕ) (ha : Antitone a) :
    (schurCoeff a (mixed A c C m)).coeff k ≤
      (schurCoeff a (mixed A c B m)).coeff k := by
  rw [coefficient c S C Z hi hl a ha, coefficient c S B Z (T.mono B C hw hi) hl a ha]
  have := (representation c S C Z k).start_finite
  have := (representation c S B Z k).start_finite
  exact Types.embedding (equivariant c S B C k hw Z) (injective M c S B C k hw) ha

end Changes

end MatroidTests

end
end CommutingLifts
