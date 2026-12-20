import PlaneGap.Report
import PlaneGap.Simultaneous

/-! Information of an observed proxy given the current prefix.
Restrictions at other times are not conditioned on. -/

noncomputable section

namespace PlaneGap.Reports

open Finset Real

variable {A B C : Type*} [Fintype A] [DecidableEq B] [DecidableEq C]
    (R : Reports A B C) (P : Law A)

theorem info_eq (j : ℕ) (x : A) :
    R.info P j x = log (∑ y with R.history j y = R.history j x, P.p y) -
      log (∑ y with R.history j y = R.history j x ∧ R.value j y = R.value j x, P.p y) := by
  simp_rw [info, Law.info, Law.cell, R.before, R.after]
  ring

variable [Fintype B] [Fintype C]

theorem proxy_cost (hp : ∀ x, 0 < P.p x) (n : ℕ) (M : ℕ → ℕ) (T : Finset A)
    (hc : ∀ j, j < n → ∀ b, (R.allowed T j b).card ≤ M j) :
    (∑ x ∈ T, P.p x * exp (∑ j ∈ range n, R.info P j x)) ≤
      ∏ j ∈ range n, (M j : ℝ) := by
  induction n generalizing T with
  | zero =>
    simp only [range_zero,sum_empty,exp_zero,mul_one,prod_empty]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun x _ _ => P.nonneg x)).trans_eq P.total
  | succ n ih =>
    simp_rw [sum_range_succ]
    rw [prod_range_succ,mul_comm]
    have hprev := ih ((R.frame n).cover T 1) fun j hj b =>
      (card_le_card (R.earlier T hj b)).trans (hc j (Nat.lt_succ_of_lt hj) b)
    have hstep := P.selected_cost (R.frame n) hp 1 T _ (R.cumulative_reads P n) _
      (R.capacity T n (M n) (hc n (Nat.lt_succ_self n)))
    exact hstep.trans (mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg _))

theorem proxy_tests {D U : Type*} [Fintype U] [DecidableEq U] [Nonempty D]
    (hp : ∀ x, 0 < P.p x) (n : ℕ) (M : ℕ → ℕ) (b : A → U)
    (T : D → A → Bool) (K L : ℝ) (hL : 0 < L)
    (hc : ∀ (d : U → D) j, j < n → ∀ u,
      (R.allowed (testUnion b T d) j u).card ≤ M j) :
    ∃ bad : Finset U, (∑ u ∈ bad, parent P b u) ≤ (∏ j ∈ range n, (M j : ℝ)) / L ∧
      ∀ u ∉ bad, ∀ t : D,
        surviving P b T (fun x => ∑ j ∈ range n, R.info P j x) K u t ≤
          L * parent P b u / exp K := by
  exact simultaneous P b T _ K _ L hL fun d => R.proxy_cost P hp n M _ (hc d)

end PlaneGap.Reports
