import EvenCotangentTop.Seven
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A nonzero minor after specialization gives a rank bound over any
field that contains the coefficient ring.  In the application it is
a ring of rational functions regular at the test data modulo seven. -/

open Matrix Module
namespace EvenCotangentTop.Seven

def keep (j : Fin 48) : Fin 63 :=
  ⟨column j.val, by unfold column; split_ifs <;> omega⟩

def equations : Matrix (Fin 48) (Fin 63) (ZMod 7) :=
  fun i j => (digit (raw i.val) j.val : ZMod 7)

theorem minor_eq : equations.submatrix id keep = sevenMinor := rfl

variable {R K : Type*} [CommRing R] [Field K]

theorem rank_from_minor (A : Matrix (Fin 48) (Fin 63) K)
    (h : (A.submatrix id keep).det ≠ 0) : A.rank = 48 := by
  have unit := (A.submatrix id keep).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  have he := Matrix.rank_of_isUnit _ unit
  rw [Fintype.card_fin] at he
  have le : (A.submatrix id keep).rank ≤ A.rank := by
    rw [← rank_transpose, ← rank_transpose A]
    exact Matrix.rank_submatrix_le keep (Equiv.refl _) A.transpose
  exact le_antisymm A.rank_le_height (he.symm.le.trans le)

private theorem nonzero_of_one {a : ZMod 7} (h : a = 1) : a ≠ 0 := by
  rw [h]
  decide +kernel

theorem mod_seven_invertible : IsUnit (equations.submatrix id keep) := by
  rw [minor_eq, Matrix.isUnit_iff_isUnit_det, seven_determinant]
  exact isUnit_one

/-- The reduction map need only be defined on the coefficient ring.
No map of characteristic-zero fields to the residue field is used. -/
theorem lift_minor (M : Matrix (Fin 48) (Fin 63) R)
    (red : R →+* ZMod 7) (incl : R →+* K) (inj : Function.Injective incl)
    (hr : red.mapMatrix (M.submatrix id keep) = sevenMinor) :
    ((M.map incl).submatrix id keep).det ≠ 0 := by
  have h : red (M.submatrix id keep).det = 1 := by
    rw [red.map_det, hr, seven_determinant]
  have hn : (M.submatrix id keep).det ≠ 0 := by
    intro hz
    exact nonzero_of_one h ((congrArg red hz).trans (map_zero red))
  change (incl.mapMatrix (M.submatrix id keep)).det ≠ 0
  rw [← incl.map_det]
  exact fun hzero => hn (inj (hzero.trans (map_zero _).symm))

theorem nullity_fifteen (M : Matrix (Fin 48) (Fin 63) R)
    (red : R →+* ZMod 7) (incl : R →+* K) (inj : Function.Injective incl)
    (hr : red.mapMatrix (M.submatrix id keep) = sevenMinor) :
    finrank K (LinearMap.ker (M.map incl).mulVecLin) = 15 := by
  have rank := rank_from_minor _ (lift_minor M red incl inj hr)
  have rn := (M.map incl).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at rn
  unfold Matrix.rank at rank
  omega

end EvenCotangentTop.Seven
