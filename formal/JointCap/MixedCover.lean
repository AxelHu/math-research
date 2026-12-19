import JointCap.Greedy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

/-! Adaptive covering by observations, starting from a uniform bound on
the best worst-cell min-entropy of every nonempty subtable. -/

noncomputable section

open Finset Real

namespace JointCap

variable {I T : Type*} [DecidableEq I] {A : Finset I} {B : T → Finset I} {b : ℝ}

def Heavy (A : Finset I) (B : T → Finset I) (b : ℝ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∃ t, exp (-b) * S.card ≤ ((S ∩ B t).card : ℝ)

theorem Heavy.contraction (h : Heavy A B b) {S : Finset I} (hs : S ⊆ A) (hn : S.Nonempty) :
    ∃ t, ((S \ B t).card : ℝ) ≤ exp (-exp (-b)) * S.card := by
  obtain ⟨t, ht⟩ := h S hs hn
  refine ⟨t, ?_⟩
  have he : ((S \ B t).card : ℝ) + (S ∩ B t).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S (B t)
  have he' := mul_le_mul_of_nonneg_right (add_one_le_exp (-exp (-b)))
    (Nat.cast_nonneg (α := ℝ) S.card)
  linarith

theorem Heavy.remaining (h : Heavy A B b) (k : ℕ) :
    ∃ D : Finset T, D.card ≤ k ∧
      ((A \ D.biUnion B).card : ℝ) ≤ exp (k * -exp (-b)) * A.card := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨D, hd, hd'⟩ := ih
    by_cases he : A \ D.biUnion B = ∅
    · exact ⟨D, Nat.le_succ_of_le hd, by rw [he, card_empty, Nat.cast_zero]; positivity⟩
    obtain ⟨t, ht⟩ := h.contraction sdiff_subset <| nonempty_iff_ne_empty.mpr he
    refine ⟨insert t D, (card_insert_le t D).trans (Nat.succ_le_succ hd), ?_⟩
    have heq : A \ (insert t D).biUnion B = (A \ D.biUnion B) \ B t := by
      ext i
      simp only [biUnion_insert, mem_sdiff, mem_union]
      tauto
    rw [heq]
    apply ht.trans
    apply (mul_le_mul_of_nonneg_left hd' (exp_pos _).le).trans
    rw [← mul_assoc, ← exp_add, Nat.cast_succ, add_mul, one_mul, add_comm (-exp (-b))]

theorem Heavy.cover (h : Heavy A B b) (ha : A.Nonempty) :
    ∃ D : Finset T, D.card ≤ ⌈exp b * (1 + log A.card)⌉₊ ∧ A ⊆ D.biUnion B := by
  let k := ⌈exp b * (1 + log A.card)⌉₊
  obtain ⟨D, hd, hr⟩ := h.remaining k
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hk : exp b * (1 + log A.card) ≤ (k : ℝ) := Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_left hk (exp_pos (-b)).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hm
  have he : exp (k * -exp (-b)) * A.card < 1 := by
    calc
      _ = exp (k * -exp (-b) + log A.card) := by rw [exp_add, exp_log ha']
      _ < 1 := exp_lt_one_iff.mpr (by linarith)
  have ha0 := card_eq_zero.mp (Nat.cast_lt_one.mp (hr.trans_lt he))
  exact ⟨D, hd, sdiff_eq_empty_iff_subset.mp ha0⟩

end JointCap
