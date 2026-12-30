module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! The cyclic distribution with smallest possible discrepancies. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

/-- The ceiling of t*d/a. -/
def rise (a d t : ℕ) := (t*d + (a-1)) / a

theorem rise_le {t k : ℕ} : rise a d t ≤ k ↔ t*d ≤ k*a := by
  unfold rise
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (NeZero.pos a), Nat.succ_mul]
  have := NeZero.pos a
  omega

theorem rise_spec (a d t : ℕ) [NeZero a] : t*d ≤ rise a d t*a :=
  rise_le.mp le_rfl

theorem rise_mono (a d : ℕ) [NeZero a] : Monotone (rise a d) := by
  intro i j h
  exact rise_le.mpr ((Nat.mul_le_mul_right d h).trans (rise_spec a d j))

@[simp] theorem rise_zero : rise a d 0 = 0 :=
  Nat.eq_zero_of_le_zero (rise_le.mpr (by simp))

theorem rise_period (t : ℕ) : rise a d (t+a) = rise a d t + d := by
  apply le_antisymm
  · rw [rise_le, add_mul, add_mul, mul_comm a]
    exact Nat.add_le_add_right (rise_spec a d t) _
  · have h := rise_spec a d (t+a)
    rw [add_mul,mul_comm a d] at h
    have hd : d ≤ rise a d (t+a) :=
      le_of_mul_le_mul_right (by omega : d*a ≤ rise a d (t+a)*a) (NeZero.pos a)
    apply Nat.add_le_of_le_sub hd
    rw [rise_le, Nat.sub_mul]
    omega

@[simp] theorem rise_full : rise a d a = d := by simpa using rise_period (a:=a) (d:=d) 0

theorem rise_subadd (u v : ℕ) : rise a d (u+v) ≤ rise a d u + rise a d v := by
  rw [rise_le, add_mul, add_mul]
  exact Nat.add_le_add (rise_spec _ _ _) (rise_spec _ _ _)

/-- Multiplicities in one period of the upper mechanical word. -/
def evenMarks (a d : ℕ) (i : Fin a) := rise a d (i.val+1) - rise a d i.val

def pref (M : Fin a → ℕ) (b : ℕ) := ∑ j ∈ range b, M (↑j : Fin a)

def size (M : Fin a → ℕ) := ∑ i, M i

theorem pref_add (M : Fin a → ℕ) (u v : ℕ) :
    pref M (u+v) = pref M u + pref (fun i => M ((↑u : Fin a)+i)) v := by
  rw [pref, pref, pref, sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => congrArg M (by
    apply Fin.ext
    simp only [Fin.val_natCast, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]))

theorem pref_full (M : Fin a → ℕ) : pref M a = size M := by
  unfold pref size
  rw [← Fin.sum_univ_eq_sum_range]
  simp

@[simp] theorem pref_period (M : Fin a → ℕ) (t : ℕ) :
    pref M (a+t) = size M + pref M t := by
  rw [pref_add,pref_full]
  simp

@[simp] theorem pref_even (t : ℕ) : pref (evenMarks a d) t = rise a d t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : a < t
    · have ha := NeZero.pos a
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht.le
      have he : size (evenMarks a d) = d := by
        rw [← pref_full,ih a ht,rise_full]
      rw [hu,pref_period,he,ih u (by omega),add_comm a,rise_period,add_comm]
    · cases t with
      | zero => simp [pref]
      | succ u =>
        have hu : u < a := by omega
        change pref _ (u+1) = _
        rw [pref,sum_range_succ, ← pref,ih u (by omega), evenMarks, Fin.val_natCast,
          Nat.mod_eq_of_lt hu, Nat.add_sub_of_le (rise_mono a d (Nat.le_succ _))]

@[simp] theorem size_even : size (evenMarks a d) = d := by
  rw [← pref_full,pref_even,rise_full]

end PhasePrices.Spectrum
