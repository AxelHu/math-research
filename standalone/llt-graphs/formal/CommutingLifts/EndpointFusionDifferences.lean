module
public import CommutingLifts.EndpointFusionLeading

/-!
# From a one-step graded kernel to every shifted forward difference
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Differences

variable {R : Type*} [CommRing R]

/-- Increment the total number of separated larger labels. -/
def delta (q : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, f, u => f u
  | k+1, f, u => delta q k f (u+1) - q^k * delta q k f u

def shift (r d m k u : ℕ) := k*((r-k)*m+d+u)

def step (r d m k u : ℕ) := (r-2*k-1)*m+(d-k)+u

theorem exponent (r d m k u : ℕ) (hk : k < d) (hr : k < r-d) :
    shift r d m (k+1) u = k + shift r d m k u + step r d m k u := by
  unfold shift step
  generalize ht : r-2*k-1 = t
  generalize hw : d-k = w
  rw [show r-(k+1) = t+k by omega, show r-k = t+k+1 by omega,
    show d = w+k by omega]
  ring

theorem higher (G : ℕ → ℕ → R) (q : R) (r c d m : ℕ) (hc : c ≤ d)
    (he : ∀ k u, k+u < min c (r-d) →
       G k (u+1) - G k u = q^(step r d m k u) * G (k+1) u)
    {k u : ℕ} (hu : k+u ≤ min c (r-d)) :
    delta q k (G 0) u = q^(shift r d m k u) * G k u := by
  induction k generalizing u with
  | zero => simp [delta, shift]
  | succ k ih =>
    have hm : k+u < min c (r-d) := by omega
    have hs : shift r d m k (u+1) = k+shift r d m k u := by
      unfold shift
      ring
    rw [delta, ih (u := u+1) (by omega), ih (u := u) (by omega),
      hs, exponent r d m k u (by omega) (by omega), pow_add,
      ← mul_assoc, ← mul_sub, he k u hm, pow_add, pow_add]
    ring

/-- The exponent of a switch class separates into site weights and
additional shifts between pairs of classes. -/
theorem split_shift (r d m k : ℕ) :
    k*((r+k)*m+(d+k)) =
      k*(m+1)+2*(k.choose 2)*(m+1)+k*(r*m+d) := by
  have h : k.choose 2 * 2 + k = k*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  calc
    _ = (k*k)*(m+1) + k*(r*m+d) := by ring
    _ = _ := by rw [← h]; ring

end Differences

end EndpointFusion

end
end CommutingLifts
