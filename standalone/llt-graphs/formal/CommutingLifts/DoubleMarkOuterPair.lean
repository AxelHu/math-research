module
public import CommutingLifts.DoubleMarkComplement
public import CommutingLifts.PowerBridgeMinor

/-!
# The two arbitrary outer vectors and the actual row and column equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace OuterPair
open Matrix hiding row col
open PowerBridge.Corner

section
variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

def tests (i k : I) (u : I → R) : Matrix (Fin 3) I R :=
  Matrix.of fun t a =>
    if t = 0 then (if i = a then 1 else 0)
    else if t = 1 then (if k = a then 1 else 0)
    else u a

variable [Fintype I]

theorem first_rows (P : Matrix I I R) (i k : I) (u : I → R) :
    (∀ a, (tests i k u * P) 0 a = P i a) ∧
    (∀ a, (tests i k u * P) 1 a = P k a) ∧
    (∀ a, (tests i k u * P) 2 a = row P u a) := by
  simp [tests, Matrix.mul_apply, row, ite_mul]

theorem last_cols (U : Matrix (Fin 3) I R) (j l : I) (v : I → R) :
    (∀ t, (U * (tests j l v)ᵀ) t 0 = U t j) ∧
    (∀ t, (U * (tests j l v)ᵀ) t 1 = U t l) ∧
    (∀ t, (U * (tests j l v)ᵀ) t 2 = col U v t) := by
  simp [tests, Matrix.mul_apply, col, mul_ite]

theorem right_zero (A : Matrix I I R) (u v : I → R)
    (hv : ∀ i, col A v i = 0) (i k j l : I) :
    ∀ t, (tests i k u * A * (tests j l v)ᵀ) t 2 = 0 := by
  intro t
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  have hm : (A * (tests j l v)ᵀ) a 2 = col A v a := by
    simp [Matrix.mul_apply, tests, col]
  rw [hm, hv, mul_zero]

theorem left_zero (A : Matrix I I R) (u v : I → R)
    (hu : ∀ j, row A u j = 0) (i k j l : I) :
    ∀ t, (tests i k u * A * (tests j l v)ᵀ) 2 t = 0 := by
  intro t
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  rw [(first_rows A i k u).2.2, hu, zero_mul]

theorem corner (A : Matrix I I R) (u v : I → R) (i k j l : I) :
    (tests i k u * A * (tests j l v)ᵀ) 2 2 = phi A u v := by
  rw [(last_cols _ j l v).2.2]
  simp only [col, phi, (first_rows A i k u).2.2]

end

theorem product_zero {R I : Type*} [CommRing R] [Fintype I] [LinearOrder I] (Y : Matrix I I R) (u v : I → R) (r : ℕ)
    (hy : ∀ i j, j ≤ i → Y i j = 0) (hn : Y^(r+2) = 0)
    (hs : Fintype.card I ≤ 2*(r+2))
    (hu : ∀ j, row (Y^(r+1)) u j = 0) (hv : ∀ i, col (Y^(r+1)) v i = 0)
    (i k j l : I) :
    ((Y^(r+1)) i j * (Y^(r+1)) k l - (Y^(r+1)) i l * (Y^(r+1)) k j) *
      phi (Y^r) u v = 0 := by
  have h := Complement.mixed_minor Y (tests i k u) (tests j l v)ᵀ r hy hn
    (by omega) (right_zero _ u v hv i k j l) (left_zero _ u v hu i k j l)
  rw [corner, (last_cols _ j l v).1, (last_cols _ j l v).2.1,
    (last_cols _ j l v).2.1, (last_cols _ j l v).1,
    (first_rows _ i k u).1, (first_rows _ i k u).2.1,
    (first_rows _ i k u).1, (first_rows _ i k u).2.1] at h
  exact h

end OuterPair

end DoubleMark

end
end CommutingLifts
