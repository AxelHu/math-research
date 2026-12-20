import HolomorphicOverlaps.PlaneSource

/-!
# Bit budgets for display and backward recognition

The count is the number of distinct state restrictions.
Every nonempty step buys a strict increase in the exponent used to
test components. The precision paid to the analytic return lemma
is measured before the step.
-/

noncomputable section
namespace HolomorphicOverlaps.History

variable {a : ℝ} {m n k l b p d : ℕ}

lemma shift (hu : a ≤ 2^k) (hn : m+k ≤ n) :
    a * (1/2 : ℝ)^n ≤ (1/2 : ℝ)^m := by
  calc
    _ ≤ 2^k * (1/2 : ℝ)^(m+k) := by
      exact mul_le_mul hu (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
        (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add, mul_left_comm, ← mul_pow]
      norm_num

lemma display (hu : a ≤ 2^l) (hl : k ≤ l) :
    a * (1/2 : ℝ)^((b+1)*l) ≤ (1/2 : ℝ)^(b*k) := by
  apply shift hu
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hl) le_rfl

lemma extra (hb : 0 < b) (hd : 0 < d) (hl : (2*p)^d*k ≤ l) :
    p^d * ((b+1)*k) + l ≤ (b+1)*l := by
  have ht : 2 ≤ (2 : ℕ)^d := by
    exact (show 2 = (2 : ℕ)^1 by simp).trans_le (Nat.pow_le_pow_right (by norm_num) hd)
  have hu : (b+1) ≤ b*2^d := (show b+1 ≤ b*2 by omega).trans (Nat.mul_le_mul_left _ ht)
  calc
    _ = (b+1)*(p^d*k) + l := by ring
    _ ≤ b*2^d*(p^d*k) + l := Nat.add_le_add (Nat.mul_le_mul_right _ hu) le_rfl
    _ = b*((2*p)^d*k) + l := by rw [mul_pow]; ring
    _ ≤ b*l + l := Nat.add_le_add (Nat.mul_le_mul_left _ hl) le_rfl
    _ = _ := (Nat.succ_mul _ _).symm

lemma step_budget (hu : a ≤ 2^l) (hb : 0 < b) (hd : 0 < d)
    (hl : (2*p)^d*k ≤ l) :
    a * (1/2 : ℝ)^((b+1)*l) ≤ (1/2 : ℝ)^(p^d*((b+1)*k)) :=
  shift hu (extra hb hd hl)

lemma finish_budget (hk : 0 < k) :
    (1/2 : ℝ)^(2*k) + (1/2 : ℝ)^(2*k) ≤ (1/2 : ℝ)^k := by
  have h := shift (a := 2) (k := 1) (m := k) (n := 2*k)
    (by norm_num) (by omega)
  rwa [two_mul ((1/2 : ℝ)^(2*k))] at h

end HolomorphicOverlaps.History
