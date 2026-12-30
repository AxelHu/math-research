module
public import CommutingLifts.OrthogonalJetsDifference
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dimension loss on the largest blocks and the exceptional next block
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Strata

theorem column_loss (d : ℕ) : 2 * (d-1) ≤ d*(d-1) := by
  rcases lt_or_ge d 2 with h|h
  · have he : d-1 = 0 := by omega
    simp [he]
  exact Nat.mul_le_mul_right _ h

/-- Sum of column deficits for an arbitrary nilpotent Jordan profile. -/
theorem orbit {ι : Type*} (A : Finset ι) (h : ι → ℕ) :
    2 * ((∑ i ∈ A, h i) - A.card) ≤ ∑ i ∈ A, h i * (h i - 1) := by
  have hs : ∑ i ∈ A, h i ≤ ∑ i ∈ A, (h i-1+1) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hs
  have he := sum_le_sum (s := A) (fun i _ => column_loss (h i))
  rw [← mul_sum] at he
  omega

theorem primitive_complement {n j : ℕ} (hn : 3 ≤ n) (hj : 0 < j) :
    2 ≤ (n-1)*j :=
  le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul (by omega) hj)

theorem step {r n j : ℕ} (hn : 2 ≤ n) :
    r ≤ n*j + ((r-1-j)+ (1-j)) := by
  have := Nat.mul_le_mul_right j hn
  omega

def cost (n r d e j : ℕ) :=
  if d+e = 1 then n*j + ((r-1-j) + (1-j)) else r-d-e

/-- The rank r-1 block leaves one extra equation on the other block at
order zero. At higher order the primitive-stratum loss takes its place. -/
theorem total {n r d e j c₁ c₂ : ℕ}
    (hn : 2 ≤ n) (h₁ : 2*d ≤ c₁) (h₂ : 2*e ≤ c₂) :
    r + (if d+e = 0 then 0 else 2) ≤ c₁+c₂ + cost n r d e j := by
  have hs := step (j := j) (r := r) hn
  unfold cost
  split_ifs <;> omega

theorem simultaneous_subregular {n r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    2 + 2 + cost n r 1 1 j = r+2 := by
  simp only [cost]
  split <;> omega

end Strata

end OrthogonalJets

end
end CommutingLifts
