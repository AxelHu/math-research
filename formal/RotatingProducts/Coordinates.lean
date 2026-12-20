import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Order
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tensor coordinates for the common exterior output in Lemma 3.1.

The first slot is written separately. The remaining slots are ordered.
Changing all coordinates of an array and contracting all but its first
slot recovers the ordinary matrix applied to a column of the array. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n k : ℕ} {𝕜 : Type*}

/-- Coordinates in the last k slots of a tensor. -/
abbrev Row (n k : ℕ) := Fin k → Fin n

/-- An array with one distinguished coordinate and k other slots. -/
abbrev ArrayOf (𝕜 : Type*) (n k : ℕ) := Fin n → Row n k → 𝕜

section Algebra

variable [CommSemiring 𝕜]

/-- Ordered tensor power of a matrix. -/
def powerEntry (R : Fin n → Fin n → 𝕜) (I J : Row n k) : 𝕜 :=
  ∏ t, R (I t) (J t)

/-- Change every slot, including the distinguished first one. -/
def transform (R : Fin n → Fin n → 𝕜) (w : ArrayOf 𝕜 n k) : ArrayOf 𝕜 n k :=
  fun j L => ∑ i, R j i * ∑ I, powerEntry R L I * w i I

/-- A coordinate left inverse. -/
def LeftInverse (S R : Fin n → Fin n → 𝕜) : Prop :=
  ∀ i j, ∑ l, S i l * R l j = if i = j then 1 else 0

theorem power_inverse {S R : Fin n → Fin n → 𝕜} (h : LeftInverse S R)
    (I J : Row n k) :
    ∑ L, powerEntry S I L * powerEntry R L J = if I = J then 1 else 0 := by
  have e : (∑ L, powerEntry S I L * powerEntry R L J) =
      ∏ t, ∑ l, S (I t) l * R l (J t) := by
    rw [Fintype.prod_sum]
    simp only [powerEntry, prod_mul_distrib]
  rw [e]
  by_cases he : I = J
  · subst J
    simp [h _ _]
  · rw [if_neg he]
    obtain ⟨t, ht⟩ : ∃ t, I t ≠ J t := by
      by_contra! hc
      exact he (funext hc)
    exact prod_eq_zero (mem_univ t) ((h _ _).trans (if_neg ht))

theorem unchange_row {S R : Fin n → Fin n → 𝕜} (h : LeftInverse S R)
    (I : Row n k) (v : Row n k → 𝕜) :
    (∑ L, powerEntry S I L * ∑ J, powerEntry R L J * v J) = v I := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, power_inverse h, ite_mul, one_mul, zero_mul]
  simp

/-- Contract a tensor in either system of coordinates. The input tensor
need not be decomposable or even alternating. -/
theorem contract {S R : Fin n → Fin n → 𝕜} (h : LeftInverse S R)
    (w : ArrayOf 𝕜 n k) (j : Fin n) (I : Row n k) :
    ∑ i, R j i * w i I = ∑ L, powerEntry S I L * transform R w j L := by
  unfold transform
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← unchange_row h I (w i), mul_sum]
  refine sum_congr rfl ?_
  intro L _
  rw [mul_left_comm]
  simp only [mul_sum]

end Algebra

section Bounds

variable [NormedField 𝕜] {C : ℝ}

theorem power_entry_norm {R : Fin n → Fin n → 𝕜} (h : ∀ i j, ‖R i j‖ ≤ C)
    (I J : Row n k) : ‖powerEntry R I J‖ ≤ C ^ k := by
  unfold powerEntry
  rw [norm_prod]
  calc
    _ ≤ ∏ _t : Fin k, C := prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
    _ = C ^ k := by simp

/-- A bound after contraction by arbitrary bounded covectors. -/
theorem contract_norm {S R : Fin n → Fin n → 𝕜}
    (h : LeftInverse S R) (hC : 0 ≤ C) (hS : ∀ i j, ‖S i j‖ ≤ C)
    (w : ArrayOf 𝕜 n k) (j : Fin n) (I : Row n k)
    {a b : ℝ} (ha : 0 ≤ a)
    (hb : ∀ L, ‖transform R w j L‖ * a ≤ b) :
    ‖∑ i, R j i * w i I‖ * a ≤ (n : ℝ) ^ k * (C ^ k * b) := by
  rw [contract h]
  calc
    _ ≤ (∑ L, ‖powerEntry S I L * transform R w j L‖) * a :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) ha
    _ ≤ ∑ _L : Row n k, C ^ k * b := by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro L _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (power_entry_norm hS I L) (hb L)
        (mul_nonneg (norm_nonneg _) ha) (pow_nonneg hC _)
    _ = _ := by simp [Row]

end Bounds

end RotatingProducts
