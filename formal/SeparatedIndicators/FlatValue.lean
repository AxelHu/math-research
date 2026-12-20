import SeparatedIndicators.Profile
import Mathlib.Algebra.BigOperators.Intervals

/-! Closed form of the action for a profile with two quadratic ends. -/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def endCost (δ p : ℝ) (m i : ℕ) :=
  (edge δ p m i-edge δ p m (i+1))^2+δ*(edge δ p m i+edge δ p m (i+1))

def primitive (δ p : ℝ) (k : ℕ) :=
  δ^2*k*(k-1)*(2*k-1)/3+δ*p*k*(2*k-1)+p^2*k

theorem step_end (δ p : ℝ) (m i : ℕ) :
    endCost δ p m i = primitive δ p (m-i)-primitive δ p (m-(i+1)) := by
  by_cases hi : i < m
  · unfold endCost edge dropAt primitive
    rw [show m-i = m-(i+1)+1 by omega]
    push_cast
    ring
  · have h : m-i = 0 := by omega
    have h' : m-(i+1) = 0 := by omega
    simp [endCost,edge,dropAt,primitive,h,h']

theorem sum_end (δ p : ℝ) {n m : ℕ} (hm : m ≤ n) :
    ∑ i ∈ range n, endCost δ p m i = primitive δ p m := by
  have hh := sum_range_sub' (fun i => primitive δ p (m-i)) n
  simpa [step_end,Nat.sub_eq_zero_of_le hm,primitive] using hh

theorem moment (δ h : ℝ) {n : ℕ} (r : ℕ → ℝ) (he : r 0 = r n) :
    action n δ h r =
      ∑ i ∈ range n, ((r (i+1)-r i)^2+δ*(2*h-r i-r (i+1))) := by
  have hsum := boundary_sum r he
  unfold action
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,hsum]
  ring

theorem flat_step (δ h p : ℝ) {n m i : ℕ} (hw : 2*m ≤ n) (hi : i < n) :
    (flat n m δ h p (i+1)-flat n m δ h p i)^2+
       δ*(2*h-flat n m δ h p i-flat n m δ h p (i+1)) =
    endCost δ p m i + endCost δ p m (n-1-i) := by
  unfold flat endCost
  rw [show n-1-i+1=n-i by omega,show n-(i+1)=n-1-i by omega]
  by_cases hmi : m ≤ i
  · rw [edge_zero δ p hmi,edge_zero δ p (show m ≤ i+1 by omega)]
    ring
  · rw [edge_zero δ p (show m ≤ n-1-i by omega),edge_zero δ p (show m ≤ n-i by omega)]
    ring

theorem flat_value {n m : ℕ} {δ h p : ℝ} (hm : 0 < m)
    (hw : 2*m ≤ n) (he : dropAt δ p m = h) :
    action n δ h (flat n m δ h p) =
      2*δ*m*h+2*h^2/m-δ^2*m*((m:ℝ)^2-1)/6 := by
  have hb : flat n m δ h p 0 = flat n m δ h p n := by
    simp only [flat,Nat.sub_zero,Nat.sub_self]
    ring
  have hh : action n δ h (flat n m δ h p) =
      ∑ i ∈ range n, (endCost δ p m i+endCost δ p m (n-1-i)) := by
    rw [moment δ h _ hb]
    exact sum_congr rfl (fun _ hi => flat_step δ h p hw (mem_range.mp hi))
  rw [hh,sum_add_distrib,sum_range_reflect (endCost δ p m),sum_end δ p (show m ≤ n by omega)]
  rw [← he]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold primitive dropAt
  field_simp
  ring

end SeparatedIndicators.Obstacle
