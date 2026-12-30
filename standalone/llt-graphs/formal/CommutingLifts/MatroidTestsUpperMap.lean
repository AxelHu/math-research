module
public import CommutingLifts.MatroidTestsUpper

/-!
# Equivariant embeddings of homogeneous cycles and a one-step comparison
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

variable (k : ℕ) (hw : ∀ J, C.M.IsBase J → B.M.IsBase J) (p : ℕ)

def includeBand : (quotient M c S C k).cycles p →ₗ[K] (quotient M c S B k).cycles p :=
  (Box.pointwise (includeAt M c S B C k hw)).restrict fun x hx =>
    ⟨by rw [Box.project_maps,hx.1],
      by rw [Box.natural (compatible M c S B C k hw),hx.2,map_zero]⟩

theorem band_injective : Function.Injective (includeBand M c S B C k hw p) := by
  intro x y he
  refine Subtype.ext (funext fun u => ?_)
  exact B.family.include_injective S ((A u).setting c) C.family k (B.stronger C hw)
    (standard _) (congrFun (congrArg Subtype.val he) u)

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U] {m : ℕ}
include Z

omit [CharZero K] [Fintype U] in
theorem band_equivariant : includeBand M c S B C k hw p ∈ Virtual.hom
    (Band.close (representation c S C Z k) p) (Band.close (representation c S B Z k) p) := by
  intro g x
  refine Subtype.ext (funext fun u => ?_)
  exact (B.family.equivariance S ((A u).setting c) C.family k (B.stronger C hw)
    ((Z.e u).permCongr g) (x.val u)).symm

variable {l : ℕ}

include S hw in
theorem upper_le (hb : T.Lower B h) (hc : T.Lower C l) (hl : Local M c T)
    (hp : n-h ≤ p) (hq : n-l ≤ p+1) (a : Fin m → ℕ) (ha : Antitone a) :
    (schurCoeff a (upper A c C m p)).coeff k ≤
      (schurCoeff a (upper A c B m p)).coeff k := by
  rw [upper_cycles c S B Z hb hl p hp a ha]
  refine (upper_bound c S C Z hc hl p hq a ha k).trans ?_
  have := Band.finite_close (representation c S C Z k) p
  have := Band.finite_close (representation c S B Z k) p
  exact Types.embedding (band_equivariant c S B C k hw p Z)
    (band_injective M c S B C k hw p) ha

end Changes

end MatroidTests

end
end CommutingLifts
