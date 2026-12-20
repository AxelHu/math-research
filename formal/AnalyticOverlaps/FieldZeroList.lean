import AnalyticOverlaps.FieldZeroFree
import AnalyticOverlaps.FieldPeel

/-!
# Linear size zero lists from a single observation

An observation above 2^(-n) and the upper bound one on the outer disk
suffice. The list need not retain multiplicities since the derivative
estimate charges every removed factor separately.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric

variable {f : ℂ → ℂ} {x : ℂ} {r M : ℝ} {n : ℕ}

namespace DiskBound

theorem list_of_lower_bound (h : DiskBound f r) (hx : ‖x‖ ≤ r) (hM : 0 < M)
    (h₀ : -Real.log ‖f x‖ ≤ M) (ht : (1 / 2 : ℝ) ^ n < ‖f x‖) :
    ∃ Z : Finset ℂ, Z.card ≤ n ∧
      ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, ‖z‖ ≤ 2 * r → (∀ a ∈ Z, ε ≤ dist z a) →
        f z ≠ 0 ∧ ‖deriv f z‖ ≤ (n / ε + 8 * M / r) * ‖f z‖ := by
  classical
  have hr := h.radius
  induction n generalizing f with
  | zero =>
    rw [pow_zero] at ht
    exact (not_le.mpr ht (h.bound _ (h.inner (by linarith)))).elim
  | succ n ih =>
    by_cases hn : ∀ a ∈ ball 0 (7 * r), f a ≠ 0
    · refine ⟨∅, by simp, ?_⟩
      intro ε he z hz _
      refine ⟨hn _ (mem_ball_zero_iff.mpr (by linarith)), ?_⟩
      apply (zeroFree_disk hr hM h.diff hn h.bound hx h₀ hz).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
    push Not at hn
    obtain ⟨a, ha, heq⟩ := hn
    have h₂ := h.doubled heq ha hx
    have hp : 0 < ‖f x‖ := lt_trans (by positivity) ht
    have hnew : (1 / 2 : ℝ) ^ n < ‖peel f r a x‖ := by
      rw [pow_succ] at ht
      linarith
    have hb : -Real.log ‖peel f r a x‖ ≤ M :=
      (neg_le_neg (Real.log_le_log hp (by linarith))).trans h₀
    obtain ⟨Z, hc, hz⟩ := ih (h.remove heq ha) hb hnew
    refine ⟨insert a Z, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_⟩
    intro ε he z hzs hsep
    obtain ⟨hne, hd⟩ := hz ε he z hzs (fun b hb => hsep _ (Finset.mem_insert_of_mem hb))
    have hrestore := h.restore heq ha hzs he (hsep _ (Finset.mem_insert_self _ _)) hne hd
    rw [Nat.cast_succ, show ((n : ℝ) + 1) / ε + 8 * M / r =
      1 / ε + ((n : ℝ) / ε + 8 * M / r) by ring]
    exact hrestore

theorem zeroList (h : DiskBound f r) (hx : ‖x‖ ≤ r) (hn : 0 < n)
    (ht : (1 / 2 : ℝ) ^ n < ‖f x‖) :
    ∃ Z : Finset ℂ, Z.card ≤ n ∧
      ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, ‖z‖ ≤ 2 * r → (∀ a ∈ Z, ε ≤ dist z a) →
        f z ≠ 0 ∧ ‖deriv f z‖ ≤ (n / ε + 8 * n / r) * ‖f z‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine h.list_of_lower_bound hx hn' ?_ ht
  have hlog := Real.log_le_log (by positivity) ht.le
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  nlinarith

end DiskBound
end AnalyticOverlaps.Field
