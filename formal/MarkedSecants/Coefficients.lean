import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Multiplicities and the two integral coefficients of the marked divisor. -/
namespace MarkedSecants

def alpha (G a : ℕ) : ℕ := (G-1).choose a - (G-1).choose (a-1)

def completions (G a : ℕ) : ℕ := G.choose (a+1) - G.choose a

theorem total_marks (G a : ℕ) :
    (a+1) * completions G a = (G-2*a-1) * G.choose a := by
  rw [completions, Nat.mul_sub, mul_comm (a+1), Nat.choose_succ_right_eq, mul_comm (a+1),
    ← Nat.mul_sub, mul_comm]
  congr 1
  omega

theorem scaled_class {G a : ℕ} (hG : 0 < G) (ha : 0 < a) :
    G * alpha G a = (G-2*a) * G.choose a := by
  have left : G * (G-1).choose a = G.choose a * (G-a) := by
    have h := Nat.choose_mul_succ_eq (G-1) a
    rw [Nat.sub_add_cancel hG, mul_comm] at h
    exact h
  have right : G * (G-1).choose (a-1) = G.choose a * a := by
    have h := Nat.add_one_mul_choose_eq (G-1) (a-1)
    rw [Nat.sub_add_cancel hG, Nat.sub_add_cancel ha] at h
    exact h
  rw [alpha, Nat.mul_sub, left, right, ← Nat.mul_sub, mul_comm]
  congr 1
  omega

theorem marked_intersection {G a : ℕ} (hG : 0 < G) (ha : 0 < a) :
    G * alpha G a - G.choose a = (a+1) * completions G a := by
  rw [scaled_class hG ha, total_marks, Nat.sub_mul (G-2*a) 1, one_mul]

theorem coefficient_relation {G a : ℕ} (ha : 0 < a) (h : 2*a ≤ G) :
    G * (G.choose a - alpha G a) = 2*a * G.choose a := by
  rw [Nat.mul_sub, scaled_class (by omega) ha, Nat.sub_mul]
  exact Nat.sub_sub_self (Nat.mul_le_mul_right _ h)

end MarkedSecants
