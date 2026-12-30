module
public import CommutingLifts.EndpointFusionInversion

/-!
# Gaussian ratios for the marking multiplicities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Series

open Differences
variable {K : Type*} [Field K]

theorem edge (t : K) (n : ℕ) : gaussian t n 0 = 1 := by
  induction n with
  | zero => simp [gaussian]
  | succ n ih => rw [gaussian, ih]; simp

/-- The two cancellative forms of the Gaussian recurrence. -/
theorem edges (t : K) (n : ℕ) {k : ℕ} (h : k ≤ n) :
    gaussian t (n+1) (k+1) * (1-t^(k+1)) = gaussian t n k * (1-t^(n+1)) ∧
    gaussian t (n+1) k * (1-t^(n+1-k)) = gaussian t n k * (1-t^(n+1)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [gaussian]
  | succ n ih =>
    have wide : ∀ j ≤ n+1,
        gaussian t (n+1) (j+1) * (1-t^(j+1)) =
        gaussian t (n+1) j * (1-t^(n+1-j)) := by
      intro j hj
      by_cases hjn : j ≤ n
      · exact (ih hjn).1.trans (ih hjn).2.symm
      obtain rfl : j = n+1 := by omega
      rw [beyond t (by omega), Nat.sub_self]
      ring
    constructor
    · rw [gaussian, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        add_mul, mul_assoc, wide k h]
      have eq : t^(n+1+1) = t^(k+1) * t^(n+1-k) := by
        rw [← pow_add, show k+1+(n+1-k) = n+1+1 by omega]
      rw [eq]
      ring
    cases k with
    | zero => simp [edge]
    | succ k =>
      rw [gaussian, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        show n+1+1-(k+1) = n+1-k by omega, add_mul, ← wide k (by omega)]
      have eq : t^(n+1+1) = t^(k+1) * t^(n+1-k) := by
        rw [← pow_add, show k+1+(n+1-k) = n+1+1 by omega]
      rw [eq]
      ring

theorem adjacent (t : K) {n k : ℕ} (h : k < n) :
    gaussian t n (k+1) * (1-t^(k+1)) = gaussian t n k * (1-t^(n-k)) := by
  obtain _ | n := n
  · omega
  exact (edges t n (by omega : k ≤ n)).1.trans (edges t n (by omega : k ≤ n)).2.symm

theorem topStep (t : K) {n k : ℕ} (h : 0 < k) (hh : k ≤ n) :
    gaussian t (n-1) (k-1) * (1-t^n) = gaussian t n k * (1-t^k) := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel h] using
    (edges t (n-1) (by omega : k-1 ≤ n-1)).1.symm

theorem lowerStep (t : K) {n k : ℕ} (h : k < n) :
    gaussian t (n-1) k * (1-t^n) = gaussian t n k * (1-t^(n-k)) := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    (edges t (n-1) (by omega : k ≤ n-1)).2.symm

def Generic (t : K) : Prop := t ≠ 0 ∧ ∀ l : ℕ, 0 < l → 1 - t^l ≠ 0

theorem nonzero {t : K} (ht : Generic t) {n k : ℕ} (h : k ≤ n) :
    gaussian t n k ≠ 0 := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    have u := adjacent t (show k < n by omega)
    exact left_ne_zero_of_mul (u.symm ▸ mul_ne_zero (ih (by omega)) (ht.2 _ (by omega)))

end Series

end EndpointFusion

end
end CommutingLifts
