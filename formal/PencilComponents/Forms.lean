import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! Successive differences of the number of forms of a fixed degree. -/
namespace PencilComponents

/-- Number of degree n monomials in v variables, written by choosing
the positions of the separators. -/
def forms (v n : ℕ) := (v-1+n).choose (v-1)

def step (v n : ℕ) := (v-1+n).choose (v-2)

@[simp] theorem forms_zero (v : ℕ) : forms v 0 = 1 := by
  simp [forms]

theorem forms_step {v : ℕ} (hv : 2 ≤ v) (n : ℕ) :
    forms v (n+1) = forms v n + step v n := by
  unfold forms step
  rw [← Nat.add_assoc, show v-1 = v-2+1 from by omega,
    Nat.choose_succ_succ, add_comm]

theorem step_mono {v : ℕ} : Monotone (step v) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold step
  rw [← Nat.add_assoc]
  exact Nat.choose_le_succ _ _

theorem step_positive {v : ℕ} (hv : 2 ≤ v) (n : ℕ) : 0 < step v n :=
  Nat.choose_pos (by omega)

theorem forms_strict {v : ℕ} (hv : 2 ≤ v) : StrictMono (forms v) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [forms_step hv]
  exact Nat.lt_add_of_pos_right (step_positive hv i)

theorem forms_one {v : ℕ} (hv : 2 ≤ v) : forms v 1 = v := by
  unfold forms
  rw [← Nat.choose_symm (show v-1 ≤ v-1+1 by omega), Nat.add_sub_cancel_left, Nat.choose_one_right]
  omega

/-- The increment over an interval increases on translation to the right. -/
theorem translate {v : ℕ} (hv : 2 ≤ v) (a n : ℕ) :
    forms v n + forms v a ≤ forms v (a+n) + 1 := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [forms_step hv, ← Nat.add_assoc, forms_step hv (a+n)]
    have := step_mono (v := v) (show n ≤ a+n by omega)
    omega

private theorem mean_last {v : ℕ} (hv : 2 ≤ v) (n : ℕ) :
    forms v (n+1) - v ≤ n * step v (n+1) := by
  induction n with
  | zero => simp [forms_one hv]
  | succ n ih =>
    rw [forms_step hv (n+1)]
    have hs : step v (n+1) ≤ step v (n+1+1) := step_mono (Nat.le_succ (n+1))
    have hmul := Nat.mul_le_mul_left n hs
    rw [Nat.succ_mul]
    omega

theorem chord {v : ℕ} (hv : 2 ≤ v) {j n : ℕ} (hj : j ≤ n) :
    n * (forms v (j+1) - v) ≤ j * (forms v (n+1) - v) := by
  induction n, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have small := (mean_last hv j).trans
      (Nat.mul_le_mul_left j (step_mono (Nat.succ_le_succ hn)))
    have big : v ≤ forms v (n+1) := by
      simpa only [forms_one hv] using (forms_strict hv).monotone (show 1 ≤ n+1 by omega)
    rw [Nat.succ_mul, forms_step hv (n+1), show forms v (n+1) + step v (n+1) - v =
      forms v (n+1) - v + step v (n+1) from by omega, Nat.mul_add]
    exact Nat.add_le_add ih small

end PencilComponents
