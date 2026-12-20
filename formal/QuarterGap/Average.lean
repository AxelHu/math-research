import QuarterGap.Shell

/-! Averaging over the change of scale, handling the bad samples and
removing the auxiliary label. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A B I J : Type*} [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]

theorem Law.avg_error [DecidableEq A] (P : Law A) (b : Finset A) (c : ℝ) :
    P.avg (fun a => if a ∈ b then c else 0) = P.weight b * c := by
  simp only [Law.avg, Law.weight, mul_ite, mul_zero, ← sum_filter, sum_mul]
  simp

theorem point_estimate (P : Law A) (M : Law B) (X : A → I) (Z : B → A → J)
    (k : ℕ) {r e : ℝ} (hr : r ≤ 1) (he : 0 ≤ e) [DecidableEq A] (b : Finset A)
    (H : ∀ a, a ∉ b → Nonempty (Shells P M X Z k r e a)) (a : A) :
    target r k (P.bucket X k a) - loss e k - (if a ∈ b then bits k else 0) ≤
      M.avg (fun m => P.info (fun x => (P.bucket X k x,Z m x)) a) := by
  by_cases ha : a ∈ b
  · rw [if_pos ha,target]
    apply le_trans _ (M.avg_nonneg fun _ => P.info_nonneg _ _)
    linarith [loss_nonneg he k, mul_nonneg (sub_nonneg.mpr hr) (bits_nonneg (P.bucket X k a))]
  obtain ⟨h⟩ := H a ha
  let f (m : B) := P.mass (fun x => (P.bucket X k x,Z m x)) (P.bucket X k a,Z m a)
  have hpos (m : B) : 0 < f m := P.mass_pos (fun x => (P.bucket X k x,Z m x)) a
  have hu := M.log_bound hpos (exp_pos _) (h.collision hr he)
  rw [log_exp] at hu
  rw [if_neg ha, sub_zero]
  change _ ≤ M.avg (fun m => -log (f m))
  rw [Law.avg_neg]
  linarith

theorem average_estimate (P : Law A) (M : Law B) (X : A → I) (Z : B → A → J)
    (k : ℕ) {r e : ℝ} (hr : r ≤ 1) (he : 0 ≤ e) (b : Finset A)
    (H : ∀ a, a ∉ b → Nonempty (Shells P M X Z k r e a)) :
    bits k - (1-r) * P.avg (fun a => bits (P.bucket X k a)) - loss e k
      - P.weight b * bits k ≤ M.avg (fun m => P.entropy (Z m)) + log (k+1) := by
  classical
  let D := P.bucket X k
  let Y := fun m a => (D a,Z m a)
  have hlabel (m : B) : P.entropy (Y m) ≤ P.entropy (Z m) + log (k+1) := by
    have hl := P.label_entropy (Z m) D (range (k+1)) (P.bucket_in X k) (by simp)
    simpa only [Y,card_range,Nat.cast_add,Nat.cast_one] using hl
  have ha := P.avg_mono (point_estimate P M X Z k hr he b H)
  simp only [target,Law.avg_sub,Law.avg_const,Law.avg_mul,Law.avg_error] at ha
  have hs := P.avg_swap M (fun a m => P.info (Y m) a)
  have hb := M.avg_mono hlabel
  rw [Law.avg_add,Law.avg_const] at hb
  exact ha.trans (hs.le.trans hb)

end QuarterGap
