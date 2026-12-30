module
public import CommutingLifts.WordBoardsHeights

/-!
# Path products satisfy the shifted divisibilities with a uniform pair of shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

variable {K : Type*} [CommRing K]

def quad (u v : K) := (X - C u) * (X - C v)

theorem monic_quad (u v : K) : (quad u v).Monic :=
  (monic_X_sub_C u).mul (monic_X_sub_C v)

theorem degree_quad [Nontrivial K] (u v : K) : (quad u v).natDegree = 2 := by
  rw [quad, (monic_X_sub_C u).natDegree_mul (monic_X_sub_C v), natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem depth_eq [Nontrivial K] (n : ℕ) (t : Parents n) (z : Coordinates n → K)
    (i : Labels n) : (branch n t z i).natDegree = depth n t i := by
  induction n with
  | zero => exact natDegree_one
  | succ n ih =>
    cases i with
    | none =>
      rw [branch, depth, (branch_monic n t.2 (suffix z) t.1).natDegree_mul (monic_X_sub_C _),
        natDegree_X_sub_C, ih]
    | some i => exact ih _ _ _

theorem product_eq (u v : K) (n : ℕ) (t : Parents n) (x : Labels n → ℤ)
    (hx : walk n t x) (i : Labels n) :
    branch n t (colour u v n t x) i =
      (X-C u)^(x i).toNat * (X-C v)^(depth n t i - (x i).toNat) := by
  induction n with
  | zero =>
    cases i
    simp [branch, depth, show x () = 0 from hx]
  | succ n ih =>
    cases i with
    | some i => exact ih _ _ hx.2 i
    | none =>
      rw [branch, depth, colour, show suffix (colour u v (n+1) t x) =
        colour u v n t.2 (suffix x) by rfl, ih _ _ hx.2]
      have e := limits n t.2 (suffix x) hx.2 t.1
      simp only [suffix] at e ⊢
      rcases hx.1 with he | he
      · rw [ite_eq_left he, show (x none).toNat = (x (some t.1)).toNat + 1 by omega,
          Nat.add_sub_add_right, pow_succ, mul_right_comm]
      · rw [ite_eq_right (by omega), he, show depth n t.2 t.1 + 1 - (x (some t.1)).toNat =
           depth n t.2 t.1 - (x (some t.1)).toNat + 1 by omega, pow_succ, mul_assoc]

theorem height_dvd (u v : K) (n : ℕ) (t : Parents n) (d : Bounds (Labels n))
    (hl : linked n t d) (hc : center d (potential n t)) (x : Labels n → ℤ)
    (hx : Points n d x) (i j : Labels n) :
    (quad u v)^(-d j i).toNat * branch n t (colour u v n t x) i ∣
    (quad u v)^(d j i).toNat * branch n t (colour u v n t x) j := by
  have h := steps n t d x hl hx
  have a := limits n t x h i
  have b := limits n t x h j
  have c := hc i j
  have e := hx.1 i j
  have f := hx.1 j i
  unfold potential at c
  rw [product_eq _ _ _ _ _ h, product_eq _ _ _ _ _ h, quad, mul_pow, mul_pow,
    mul_mul_mul_comm, mul_mul_mul_comm ((X - C u)^(d j i).toNat),
    ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

end WordBoards

end
end CommutingLifts
