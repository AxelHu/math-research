import PlaneGap.Bound
import PlaneGap.Exchange

/-! Information of a finite observation and its conditional comparison. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B]
  (P : Law A) (E : A → Bool) (F : View A B)

theorem hits_pos (x : A) (hx : 0 < P.p x) (he : E x = true) (i : ℕ) :
    0 < P.hits E F i (F.obs i x) := by
  have ha : 0 < P.weight E x := by simpa [weight, he] using hx
  exact ha.trans_le (single_le_sum (f := P.weight E)
    (fun y _ => P.weight_nonneg E y) (mem_filter.mpr ⟨mem_univ _, rfl⟩))

theorem cell_given (h : 0 < P.mass E) (i : ℕ) (b : B) :
    (P.given E h).cell F i b = P.hits E F i b / P.mass E := by
  simp only [cell, given, hits, div_eq_mul_inv, ← sum_mul]

def info (i : ℕ) (x : A) : ℝ := -log (P.cell F i (F.obs i x))

theorem info_change (h : 0 < P.mass E) (x : A) (hx : 0 < P.p x)
    (he : E x = true) (i : ℕ) :
    P.info F i x - (P.given E h).info F i x =
      P.logPosterior E F i x - log (P.mass E) := by
  have hp := P.hits_pos E F x hx he i
  have hc := hp.trans_le (P.hits_le E F i _)
  unfold info logPosterior
  rw [cell_given, log_div hp.ne' h.ne', log_div hp.ne' hc.ne']
  ring

theorem portion_change (h : 0 < P.mass E) (x : A) (hx : 0 < P.p x)
    (he : E x = true) (w : ℕ → A → ℝ) (l r : ℕ) :
    portion (P.info F) w l r x - portion ((P.given E h).info F) w l r x =
      portion (P.logPosterior E F) w l r x := by
  unfold portion
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub]
  congr 1
  linarith [P.info_change E F h x hx he i, P.info_change E F h x hx he (i+1)]

theorem avg_sq (P : Law A) (f : A → ℝ) :
    (P.avg f) ^ 2 ≤ P.avg (fun a => f a ^ 2) := by
  have h := P.avg_nonneg (fun a => sq_nonneg (f a - P.avg f))
  simp only [sub_sq, Law.avg_add, Law.avg_sub, Law.avg_mul_right, Law.avg_mul,
    Law.avg_const] at h
  linarith

end Law

end PlaneGap
