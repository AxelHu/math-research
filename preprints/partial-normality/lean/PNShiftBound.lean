import PNUniformTail

/-! # Truncating at half the prescribed deviation -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace Deviation.Series

variable (S : Series)

def shifted (k : ℕ) : Series where
  w i := S.w (k+i)
  u i := S.u (k+i)
  pos := S.pos_all (k+0)
  twice i := S.twice (k+i)
  bound i := S.bound (k+i)

theorem remove_prefix {k n : ℕ} (hkn : k ≤ n) {u : ℝ} (hk : (k:ℝ) ≤ u*n/2) :
    {x | u*n ≤ ∑ i ∈ range n, S.row i x} ⊆
    {x | u*n/2 ≤ ∑ i ∈ range (n-k), (S.shifted k).row i x} := by
  intro x hx
  have low : ∑ i ∈ range k, S.row i x ≤ (k:ℝ) := by
    refine (sum_le_sum (s := range k) (g := fun _ => (1:ℝ))
      (fun i _ => (le_abs_self _).trans (S.row_le i x))).trans ?_
    simp
  have parts := sum_range_add (fun i => S.row i x) k (n-k)
  rw [Nat.add_sub_of_le hkn] at parts
  change u*n ≤ ∑ i ∈ range n, S.row i x at hx
  change u*n/2 ≤ ∑ i ∈ range (n-k), S.row (k+i) x
  linarith

theorem effective_rate {n k : ℕ} {d u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/8) :
    d*u^2*n/4 ≤ d*u*(u*n/2) - 2*(d*u)^2*((n-k:ℕ):ℝ) := by
  have hk : ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*(d*u)^2)
  have h' := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 2*d*u^2*n by positivity)
  linarith

theorem effective_cost {n k : ℕ} {A d u β : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hb : 2*d ≤ β) (hk : u*n/2 ≤ (k:ℝ)+1) :
    (A*Real.exp (-β*k)) * ((1+d*u)^(n-k)-1) ≤ A*Real.exp β := by
  have hp : 1+d*u ≤ Real.exp (d*u) := by linarith [Real.add_one_le_exp (d*u)]
  have ha : (1+d*u)^(n-k)-1 ≤ Real.exp (n*(d*u)) := by
    rw [Real.exp_nat_mul]
    have h0 : 1 ≤ 1+d*u := by linarith [mul_nonneg hd hu]
    exact (sub_le_self _ zero_le_one).trans
      ((pow_le_pow_right₀ h0 (Nat.sub_le n k)).trans
        (pow_le_pow_left₀ (by positivity) hp n))
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A*Real.exp (-β*k))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  have ht : 0 ≤ β := by linarith
  have q := mul_le_mul_of_nonneg_left hk ht
  have r := mul_le_mul_of_nonneg_right hb (show 0 ≤ u*n/2 by positivity)
  linarith

end Deviation.Series

end Normality
