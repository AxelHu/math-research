import PlaneGap.Report

/-! The conditional exponential estimate with an explicit quadratic error. -/

noncomputable section

namespace PlaneGap

open Finset Real

theorem exp_error (x L : ℝ) (h : |x| ≤ L) (hL : L ≤ 1) :
    exp x ≤ exp (L^2) + x := by
  have ht := (le_abs_self (exp x - 1 - x)).trans (abs_exp_sub_one_sub_id_le (h.trans hL))
  have hs : x^2 ≤ L^2 := by nlinarith [abs_nonneg x,sq_abs x]
  linarith [add_one_le_exp (L^2)]

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (P : Law A)

theorem weighted_sign (H : A → B) (w g : A → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ x y, H x = H y → w x = w y)
    (hg : ∀ b, ∑ x with H x = b, P.p x * g x ≤ 0) :
    P.avg (fun x => w x * g x) ≤ 0 := by
  rw [avg, ← sum_fiberwise univ H]
  apply sum_nonpos
  intro b _
  by_cases h : (univ.filter fun x => H x = b) = ∅
  · simp [h]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  apply le_of_eq_of_le _ (mul_nonpos_of_nonneg_of_nonpos (hw a) (hg b))
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [hr x a ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm), mul_left_comm]

theorem moment_step (H : A → B) (w g : A → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ x y, H x = H y → w x = w y)
    (hg : ∀ b, ∑ x with H x = b, P.p x * g x ≤ 0)
    (θ L : ℝ) (ht : 0 ≤ θ) (hl : θ*L ≤ 1) (hb : ∀ x, |g x| ≤ L) :
    P.avg (fun x => w x * exp (θ * g x)) ≤ P.avg w * exp ((θ*L)^2) := by
  calc
    _ ≤ P.avg (fun x => w x * exp ((θ*L)^2) + θ * (w x * g x)) := by
      apply P.avg_mono
      intro x
      have hz : |θ * g x| ≤ θ * L := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hb x) ht
      have hc := mul_le_mul_of_nonneg_left (exp_error _ _ hz hl) (hw x)
      exact hc.trans_eq (by ring)
    _ ≤ _ := by
      rw [avg_add,avg_mul_right,avg_mul]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
        (P.weighted_sign H w g hw hr hg))

end Law

end PlaneGap
