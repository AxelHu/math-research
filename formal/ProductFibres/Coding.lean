import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact labels and a bounded auxiliary code. The original labels may
be coarser in some fibres and finer in others. There is no independence
assumption between any of the three observations.
-/

namespace ProductFibres
open Finset Real

variable {I A B C : Type*} [Fintype I]

noncomputable def mass (p : I → ℝ) (f : I → A) (a : A) : ℝ := by
  classical
  exact ∑ i with f i = a, p i

theorem mass_pos {p : I → ℝ} (hp : ∀ i, 0 < p i) (f : I → A) (i : I) :
    0 < mass p f (f i) := by
  classical
  exact (hp i).trans_le (single_le_sum (f := p) (fun j _ => (hp j).le)
    (mem_filter.mpr ⟨mem_univ i, rfl⟩))

noncomputable def info (p : I → ℝ) (f : I → A) :=
  ∑ i, p i * (-log (mass p f (f i)))

variable [Fintype A] [Fintype C]

theorem code_ratio {p : I → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (read : I → A) (target : I → B) (extra : I → C)
    (decode : ∀ i j, read i = read j → extra i = extra j → target i = target j) :
    ∑ i, p i * (mass p read (read i) / mass p target (target i)) ≤
      (Fintype.card C : ℝ) := by
  classical
  let t (i : I) := (read i, extra i)
  have hf (a : A × C) :
      (∑ i with t i = a, p i * (mass p read (read i) / mass p target (target i)))
        ≤ mass p read a.1 := by
    by_cases ha : (univ.filter (fun i => t i = a)).Nonempty
    · obtain ⟨i, hi⟩ := ha
      have h : t i = a := (mem_filter.mp hi).2
      have ht (j : I) (hj : j ∈ univ.filter (fun j => t j = a)) :
          target j = target i := by
        have e : t j = t i := (mem_filter.mp hj).2.trans h.symm
        exact decode _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
      have hb : (∑ j with t j = a, p j) ≤ mass p target (target i) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj => mem_filter.mpr ⟨mem_univ _, ht j hj⟩
        · exact fun j _ _ => (hp j).le
      have hm : 0 < mass p read a.1 := by
        rw [← h]
        exact mass_pos hp read i
      calc
        _ = (∑ j with t j = a, p j) * (mass p read a.1 / mass p target (target i)) := by
          rw [sum_mul]
          refine sum_congr rfl fun j hj => ?_
          have e : read j = a.1 := congrArg Prod.fst (show t j = a from (mem_filter.mp hj).2)
          rw [e, ht j hj]
        _ ≤ mass p target (target i) * (mass p read a.1 / mass p target (target i)) :=
          mul_le_mul_of_nonneg_right hb (div_pos hm (mass_pos hp target i)).le
        _ = mass p read a.1 := mul_div_cancel₀ _ (mass_pos hp target i).ne'
    · rw [not_nonempty_iff_eq_empty.mp ha, sum_empty]
      exact sum_nonneg (fun j _ => (hp j).le)
  rw [← sum_fiberwise univ t]
  apply (sum_le_sum (fun a _ => hf a)).trans
  have hh : ∑ a, mass p read a = 1 := (sum_fiberwise univ read p).trans hs
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hh, mul_one]
  exact le_rfl

theorem calendar_entropy [Nonempty C] {p : I → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (read : I → A) (target : I → B) (extra : I → C)
    (decode : ∀ i j, read i = read j → extra i = extra j → target i = target j) :
    info p target ≤ info p read + log (Fintype.card C) := by
  let N : ℝ := Fintype.card C
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let r (i : I) := mass p read (read i) / mass p target (target i)
  have hb : ∑ i, p i * r i ≤ N := code_ratio hp hs read target extra decode
  have hu : ∑ i, (p i * r i * N⁻¹ - p i) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_mul, hs, sub_nonpos, ← div_eq_mul_inv, div_le_one hn]
    exact hb
  have hq (i : I) : p i * (-log (mass p target (target i))) ≤
      p i * (-log (mass p read (read i))) + p i * log N + (p i * r i * N⁻¹ - p i) := by
    have hx := mass_pos hp read i
    have hy := mass_pos hp target i
    have hr : 0 < r i := div_pos hx hy
    have h := Real.log_le_sub_one_of_pos (div_pos hr hn)
    rw [Real.log_div hr.ne' hn.ne', div_eq_mul_inv (r i) N] at h
    have he : log (r i) = log (mass p read (read i)) - log (mass p target (target i)) :=
      Real.log_div hx.ne' hy.ne'
    rw [he] at h
    linarith [mul_le_mul_of_nonneg_left h (hp i).le]
  have out := sum_le_sum (s := univ) (fun i _ => hq i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs, one_mul] at out
  exact out.trans (add_le_of_nonpos_right hu)

end ProductFibres
