module
public import CommutingLifts.MatroidTestsFrobenius
public import CommutingLifts.CollisionsForestBoard

/-!
# Undoing a filtration change on a common slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u p

open Equiv Matrix Degree Coordinate Stock Restrictions
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion Collisions.Motion.Arrow
attribute [local instance high] Collisions.Split.regionEq

namespace Move

variable {s d : ℕ} {I : Type u} [LinearOrder I] {K : Type*} [Field K]
    {R U : Type p} [SemilatticeInf R] [OrderTop R] [SemilatticeInf U] [OrderTop U]
    {A B D E : Labelled I} {P : Matrix (Std B.V) (Std A.V) K}
    {Q : Matrix (Std D.V) (Std B.V) K}
    (S : Slice K s d) (c : I → Clr s) (F : Flats s d R) (G : Flats s d U)
    (hp : Flow A B P)

/-- Take the matrix in the original free bases before tensoring.
The entries, including the entries of any available inverse,
are evaluated by the same ring homomorphism. -/
def matrix (π : Part s) := (hp.all c π).spec.map S.subst

def partMap (π : Part s) : (Tab A.grid → Pol K d) →ₗ[K] (Tab B.grid → Pol K d) :=
  (matrix S c hp π).mulVecLin.restrictScalars K

def localMap (π : Part s) := (partMap S c hp π).toAddMonoidHom

theorem graded (π : Part s) (i j) :
    slice (deg (B.setting c) π i) (deg (A.setting c) π j) (matrix S c hp π i j) =
      matrix S c hp π i j := by
  rw [matrix, Matrix.map_apply, S.map_slice, (hp.all c π).spec_degree]

theorem compatible : Flats.Compatible S (complex (A.setting c) K) (complex (B.setting c) K)
    (localMap S c hp) := by
  intro π x
  change _ *ᵥ (matrix S c hp π *ᵥ x) = matrix S c hp ⊥ *ᵥ _
  rw [mulVec_mulVec, mulVec_mulVec, Slice.matrix, matrix, Slice.matrix, matrix,
    ← Matrix.map_mul, ← Matrix.map_mul, (hp.all c π).spec_natural _ _]

theorem part_square {L : Matrix (Std E.V) (Std A.V) K}
    {M : Matrix (Std D.V) (Std E.V) K} (hq : Flow B D Q)
    (hr : Flow A E L) (hs : Flow E D M) (he : Q * P = M * L)
    (π : Part s) (x : Tab A.grid → Pol K d) :
    partMap S c hq π (partMap S c hp π x) = partMap S c hs π (partMap S c hr π x) := by
  change matrix S c hq π *ᵥ (matrix S c hp π *ᵥ x) =
    matrix S c hs π *ᵥ (matrix S c hr π *ᵥ x)
  simp only [mulVec_mulVec, matrix, ← Matrix.map_mul, ← CarriesAt.spec_comp]
  rw [CarriesAt.spec_congr _ _ he]

theorem part_bijective (π : Part s) {L : Matrix (Std A.V) (Std B.V) K}
    (hu : CarriesAt B A L c π) (hl : L * P = 1) (hr : P * L = 1) :
    Function.Bijective (partMap S c hp π) := by
  let inv := (hu.spec.map S.subst).mulVec
  have h1 : Function.LeftInverse inv (partMap S c hp π) := by
    intro x
    change hu.spec.map S.subst *ᵥ (matrix S c hp π *ᵥ x) = _
    rw [mulVec_mulVec, matrix, ← Matrix.map_mul, hu.spec_undo _ hl,
      Matrix.map_one, Matrix.one_mulVec]
    · exact map_zero _
    · exact map_one _
  have h2 : Function.RightInverse inv (partMap S c hp π) := by
    intro x
    change matrix S c hp π *ᵥ (hu.spec.map S.subst *ᵥ x) = _
    rw [mulVec_mulVec, matrix, ← Matrix.map_mul, (hp.all c π).spec_undo _ hr,
      Matrix.map_one, Matrix.one_mulVec]
    · exact map_zero _
    · exact map_one _
  exact ⟨h1.injective,h2.surjective⟩

end Move

end MatroidTests

end
end CommutingLifts
