module

public import OrderedGluing.Paths
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The ballot bound in closed form

The recurrence counts walks of n steps starting at height d, never
going below zero and finishing at height zero. We prove the reflection
formula directly from Pascal's identity.
-/

namespace OrderedPhases.Power.Stack

theorem ballot_zero {n d : ℕ} (h : n < d) : ballot d n = 0 := by
  induction n generalizing d with
  | zero => simp [ballot, Nat.ne_of_gt h]
  | succ n ih =>
    have h₁ : n < d+1 := by omega
    have h₂ : n < d-1 := by omega
    simp [ballot, ih h₁, ih h₂]

theorem ballot_formula (n d k : ℕ) (h : n = 2*k + d) :
    ballot d n + n.choose (k+d+1) = n.choose k := by
  induction n generalizing d k with
  | zero =>
    have hd : d = 0 := by omega
    have hk : k = 0 := by omega
    subst d k
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      have hd : d = n+1 := by omega
      subst d
      have h₀ := ih n 0 (by omega)
      simp only [Nat.zero_add, Nat.choose_succ_self, Nat.choose_zero_right, Nat.add_zero] at h₀
      simp [ballot, ballot_zero (show n < n+1+1 by omega), h₀]
    | succ k =>
      cases d with
      | zero =>
        have h₁ := ih 1 k (by omega)
        rw [ballot, ite_eq_left rfl, Nat.add_zero, Nat.zero_add, Nat.add_zero,
          Nat.choose_succ_succ, Nat.choose_succ_succ n k]
        simp only [Nat.succ_eq_add_one] at *
        omega
      | succ d =>
        have h₁ := ih (d+2) k (by omega)
        have h₂ := ih d (k+1) (by omega)
        rw [ballot, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
          Nat.choose_succ_succ, Nat.choose_succ_succ n k]
        have he : k + (d+2) = k.succ + d.succ := by omega
        have hf : k + 1 + d + 1 = k.succ + d.succ := by omega
        rw [he] at h₁
        rw [hf] at h₂
        simp only [Nat.succ_eq_add_one] at *
        rw [show d + 1 + 1 = d + 2 by omega]
        omega

def budget (k : ℕ) := (2*k).choose k - (2*k).choose (k+1)

theorem ballot_budget (k : ℕ) : ballot 0 (2*k) = budget k := by
  have h := ballot_formula (2*k) 0 k (by omega)
  unfold budget
  rw [Nat.add_zero] at h
  omega

theorem budget_le (k : ℕ) : budget k ≤ 4^k := by
  rw [← ballot_budget, show (4 : ℕ) = 2^2 by rfl, ← pow_mul]
  exact ballot_le _ _

theorem budget_four : budget 4 = 14 := by rfl

end OrderedPhases.Power.Stack
