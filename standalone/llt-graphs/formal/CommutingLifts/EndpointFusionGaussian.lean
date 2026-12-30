module
public import CommutingLifts.EndpointFusionStirling

/-!
# Gaussian interpolation of the graded fusion characters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Differences

variable {R : Type*} [CommRing R]

/-- Pascal recurrence with the power on the unchanged selection. -/
def gaussian (q : R) : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => q^k * gaussian q n k + if k = 0 then 0 else gaussian q n (k-1)

theorem beyond (q : R) {k n : ℕ} (hk : n < k) : gaussian q n k = 0 := by
  induction n generalizing k with
  | zero => simp [gaussian, show k ≠ 0 by omega]
  | succ n ih =>
    rw [gaussian, ih (show n < k by omega), ih (show n < k-1 by omega)]
    simp

theorem pascal (q : R) (n : ℕ) (g : ℕ → R) :
    (∑ j ∈ range (n+1+1), gaussian q (n+1) j * g j) =
    ∑ j ∈ range (n+1), gaussian q n j * (q^j*g j+g (j+1)) := by
  have h : ∀ j, gaussian q (n+1) j =
      q^j * gaussian q n j + if j = 0 then 0 else gaussian q n (j-1) :=
    fun j => by rw [gaussian]
  simp only [h, add_mul, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_range_succ, beyond q (show n < n+1 by omega), mul_zero, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by ring
  · rw [sum_range_succ']
    simp

theorem newton (q : R) (n : ℕ) (f : ℕ → R) (u : ℕ) :
    f (n+u) = ∑ j ∈ range (n+1), gaussian q n j * delta q j f u := by
  induction n generalizing u with
  | zero => simp [gaussian, delta]
  | succ n ih =>
    rw [show n+1+u = n+(u+1) by omega, ih, pascal]
    apply sum_congr rfl
    intro j _
    rw [show delta q (j+1) f u =
      delta q j f (u+1) - q^j * delta q j f u from rfl]
    ring

theorem character (G : ℕ → ℕ → R) (q : R) (r c d m : ℕ) (hc : c ≤ d)
    (he : ∀ k u, k+u < min c (r-d) →
       G k (u+1) - G k u = q^(step r d m k u) * G (k+1) u)
    {u : ℕ} (hu : u ≤ min c (r-d)) :
    G 0 u = ∑ j ∈ range (u+1),
      q^(j*((r-j)*m+d)) * gaussian q u j * G j 0 := by
  have hn := newton q u (G 0) 0
  rw [Nat.add_zero] at hn
  refine hn.trans (sum_congr rfl fun j hj => ?_)
  have h : j ≤ u := by simpa using hj
  rw [higher G q r c d m hc he (by omega)]
  simp only [shift, Nat.add_zero]
  ring

end Differences

end EndpointFusion

end
end CommutingLifts
