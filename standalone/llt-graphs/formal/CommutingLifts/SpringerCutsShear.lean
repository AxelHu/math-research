module
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Ring

/-!
# A simple-root test on a marked entry and on a diagonal selector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Shear
open Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

def plus (i j : ι) (z : K) : Matrix ι ι K := 1 + single i j z

def minus (i j : ι) (z : K) : Matrix ι ι K := 1 - single i j z

theorem cancel (i j : ι) (h : i ≠ j) (z : K) :
    minus i j z * plus i j z = 1 := by
  unfold minus plus
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    single_mul_single_of_ne z i j i (Ne.symm h) z, add_zero, add_sub_cancel_right]

theorem left (i j a b : ι) (z : K) (Y : Matrix ι ι K) :
    (single i j z * Y) a b = if i = a then z * Y j b else 0 := by
  by_cases h : i = a <;> simp [Matrix.mul_apply, single_apply, h]

theorem right (i j a b : ι) (z : K) (Y : Matrix ι ι K) :
    (Y * single i j z) a b = if j = b then Y a i * z else 0 := by
  by_cases h : j = b <;> simp [Matrix.mul_apply, single_apply, h]

theorem entry (i j a b : ι) (z : K) (Y : Matrix ι ι K) :
    (plus i j z * Y * minus i j z) a b =
      Y a b + (if i = a then z * Y j b else 0) -
      (if j = b then (Y a i + (if i = a then z * Y j i else 0)) * z else 0) := by
  unfold plus minus
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, right,
    Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply, left, left]

theorem pad_right (i j a b : ι) (ha : i ≠ a) (hb : j ≠ b)
    (Y : Matrix ι ι K) (z : K) : (plus i j z * Y * minus i j z) a b = Y a b := by
  simp [entry, ha, hb]

theorem strict (i j a b : ι) (Y : Matrix ι ι K) (low : Y j i = 0) (z : K) :
    (plus i j z * Y * minus i j z) a b =
      Y a b + z * ((if i = a then Y j b else 0) - (if j = b then Y a i else 0)) := by
  rw [entry, low]
  split_ifs <;> ring

theorem selector (i j : ι) (neq : i ≠ j) (s : ι → K) (z : K) :
    minus i j z * diagonal s * plus i j z =
      diagonal s + z • single i j (s i - s j) := by
  ext a b
  have eq : minus i j z = plus i j (-z) := by
    ext u v
    simp [minus, plus, sub_eq_add_neg, single_apply, apply_ite (fun x : K => -x)]
  have eq' : plus i j z = minus i j (-z) := by
    ext u v
    simp [minus, plus, sub_eq_add_neg, single_apply, apply_ite (fun x : K => -x)]
  rw [eq, eq', strict _ _ _ _ _ (diagonal_apply_ne _ (Ne.symm neq))]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, single_apply]
  by_cases h : i = a <;> by_cases g : j = b
  · subst a b
    simp [neq]
    ring
  · subst a
    simp [g]
  · subst b
    simp [h, Ne.symm h]
  · simp [h, g]

end Shear

end SpringerCuts

end
end CommutingLifts
