import ReflectedPins.RationalGrid

/-! Layer-cake upper bound by a telescoping grid charge, valid also at threshold ties. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Threshold

def tick (q c : ℝ) (i : ℕ) : ℝ := if q*(1-point i) ≤ c then 1 else 0

theorem tick_nn (q c : ℝ) (i : ℕ) : 0 ≤ tick q c i := by
  unfold tick
  split <;> norm_num

def balance (q c : ℝ) (i : ℕ) := max (c-q*(1-point i)) 0

theorem tick_cost {q : ℝ} (hq : 0 ≤ q) (c : ℝ) (i : ℕ) :
    (q*3/256)*tick q c i ≤ balance q c (i+1)-balance q c i := by
  have hs : c-q*(1-point (i+1))=c-q*(1-point i)+q*3/256 := by
    unfold point
    rw [Nat.cast_succ]
    ring
  unfold balance tick
  rw [hs]
  split
  · rename_i h
    have hh := sub_nonneg.mpr h
    rw [max_eq_left (by positivity : 0 ≤ c-q*(1-point i)+q*3/256),max_eq_left hh]
    linarith
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,sub_zero]
    exact le_max_right _ _

theorem price_all {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) :
    (q*3/256)*∑ i ∈ range 64, tick q c i ≤ c := by
  rw [mul_sum]
  apply le_trans (sum_le_sum fun i _ => tick_cost hq c i)
  rw [sum_range_sub]
  apply (sub_le_self _ (le_max_right _ _)).trans
  rw [balance,show point 64=1 by norm_num [point],sub_self,mul_zero,sub_zero,max_eq_left hc]

end Threshold

end ReflectedPins
