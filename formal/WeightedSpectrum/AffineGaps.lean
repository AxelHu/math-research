import WeightedSpectrum.AffineLattice

/-! An elementary coefficient bound for the Dyck gaps. Using natural
numbers throughout avoids a radius-of-convergence assumption.
The formula is the finite counterpart of evaluation at z = 1/3. -/

namespace WeightedSpectrum.Affine.System
open Finset
variable (S : System)

def gapSum (k : ℕ) : ℕ :=
  ∑ m ∈ range (k+1), (3 * S.b)^(k-m) * S.multiplicity m

private theorem gapSum_succ (k : ℕ) :
    S.gapSum (k+1) = 3 * S.b * S.gapSum k + 2 * S.b^(k+1) := by
  unfold gapSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [show k+1-m = (k-m)+1 by omega, pow_succ']
    exact mul_assoc _ _ _
  · simp [multiplicity]

theorem gapSum_exact (k : ℕ) :
    S.gapSum k + S.b^k = 2 * (3 * S.b)^k := by
  induction k with
  | zero => simp [gapSum, multiplicity]
  | succ k ih =>
    rw [S.gapSum_succ]
    calc
      _ = 3 * S.b * (S.gapSum k + S.b^k) := by rw [pow_succ]; ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem gapSum_le (k : ℕ) : S.gapSum k ≤ 2 * (3 * S.b)^k := by
  rw [← S.gapSum_exact]
  exact Nat.le_add_right _ _

theorem gap_step (k l : ℕ) :
    (∑ m ∈ range (k+1),
      ((3 * S.b)^(k-m) * (2*S.d)^l) * (S.multiplicity m * S.d)) ≤
      (3 * S.b)^k * (2*S.d)^(l+1) := by
  calc
    _ = S.gapSum k * ((2*S.d)^l * S.d) := by
      rw [gapSum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * (3 * S.b)^k) * ((2*S.d)^l * S.d) :=
      Nat.mul_le_mul_right _ (S.gapSum_le k)
    _ = _ := by rw [pow_succ]; ring

end WeightedSpectrum.Affine.System
