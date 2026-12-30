module
public import CommutingLifts.EndpointFusionCentralizer

/-!
# The column inequality for the square of a homogeneous nilpotent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Strings

variable {ι : Type*}

/-- The sublengths of an alternating string. -/
def first (n : ℕ) (b : Bool) := if b then (n+1)/2 else n/2
def second (n : ℕ) (b : Bool) := first n (!b)

theorem pairCounts (I : Finset ι) (len : ι → ℕ) (start : ι → Bool)
    (k : ℕ) :
    let a := count I (fun i => first (len i) (start i)) k
    let b := count I (fun i => second (len i) (start i)) k
    let u := count I len (2*k)
    let v := count I len (2*k+1)
    (a+b=u+v) ∧ a ≤ u ∧ b ≤ u := by
  simp only [count, ← sum_add_distrib]
  refine ⟨sum_congr rfl ?_, sum_le_sum ?_, sum_le_sum ?_⟩
  all_goals
    intro i _
    rcases Bool.eq_false_or_eq_true (start i) with h | h <;>
      simp [second, first, h] <;> split_ifs <;> omega

/-- This is the comparison for each pair of consecutive columns,
including the case when the last column is unpaired. -/
theorem cost (a b u v : ℤ) (he : a+b=u+v) (ha : a ≤ u) (hb : b ≤ u) :
    a^2 + b^2 ≤ u^2 + v^2 := by
  have hp : 0 ≤ (u-a)*(u-b) := mul_nonneg (by omega) (by omega)
  have hv : v = a+b-u := by omega
  rw [hv]
  nlinarith

theorem square_cost (I : Finset ι) (len : ι → ℕ) (start : ι → Bool) (n : ℕ) :
    (∑ i ∈ range n, count I (fun j => first (len j) (start j)) i ^ 2) +
    (∑ i ∈ range n, count I (fun j => second (len j) (start j)) i ^ 2)
    ≤ ∑ i ∈ range (2*n), count I len i ^ 2 := by
  have h : (∑ i ∈ range (2*n), count I len i ^ 2) =
      ∑ i ∈ range n, (count I len (2*i)^2 + count I len (2*i+1)^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]
  rw [h, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := pairCounts I len start i
  exact cost _ _ _ _ h₁.1 h₁.2.1 h₁.2.2

end Strings

end EndpointFusion

end
end CommutingLifts
