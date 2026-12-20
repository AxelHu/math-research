import QuarterGap.Deficit

/-! An unconditional finite window bound with an observable error.
No separation, regularity, grid-mass or independence assumption on
the pair (X,Y) is used. Dilations have their own independent law. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A : Type*} [Fintype A] {k : ℕ} {X Y : A → ℝ} {r C w : ℝ}

theorem deficit_point (P : Law A) (hC : 1 ≤ C) (hr : r ≤ 1)
    (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) (a : A) :
    target r k (P.bucket (cell X) k a) - loss (deficit P X Y k r C a) k ≤
      (uniform k).avg (fun m => P.info
        (fun j => (P.bucket (cell X) k j,observe X Y m j)) a) := by
  classical
  have h := (deficit_regular P X Y k r hC a).shells hC (deficit_exp P X Y k r hC a) hy
  have hl := point_estimate P (uniform k) (cell X) (observe X Y) k hr
    (deficit_nonneg P X Y k r hC a) (univ.erase a) h a
  simpa only [notMem_erase, if_false, sub_zero] using hl

theorem deficit_average (P : Law A) (hC : 1 ≤ C) (hr : r ≤ 1)
    (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) :
    bits k - (1-r) * P.avg (fun a => bits (P.bucket (cell X) k a)) -
      (3 * P.avg (deficit P X Y k r C) + log 2 + 2 * log (k+1)) ≤
      (uniform k).avg (fun m => P.entropy (observe X Y m)) := by
  let D := P.bucket (cell X) k
  let U := fun (m : Param k) a => (D a,observe X Y m a)
  have hlabel (m : Param k) : P.entropy (U m) ≤ P.entropy (observe X Y m) + log (k+1) := by
    have hl := P.label_entropy (observe X Y m) D (range (k+1))
      (P.bucket_in (cell X) k) (by simp)
    simpa only [U,card_range,Nat.cast_add,Nat.cast_one] using hl
  have ha := P.avg_mono (deficit_point (X := X) P hC hr hy)
  simp only [target,loss,Law.avg_sub,Law.avg_const,Law.avg_mul,Law.avg_add] at ha
  have hs := P.avg_swap (uniform k) (fun a m => P.info (U m) a)
  have hb := (uniform k).avg_mono hlabel
  rw [Law.avg_add,Law.avg_const] at hb
  have h := ha.trans (hs.le.trans hb)
  linarith

/-- The entire right-side error is a finite expression in the input
law. In particular, the law may assign highly nonuniform mass to cells. -/
theorem explicit_window (P : Law A) (hC : 1 ≤ C) (hr : r ≤ 1) (hw : 0 ≤ w)
    (hx : ∀ a, 0 ≤ X a ∧ X a < (2 : ℝ)^k) (hy : ∀ a b, |Y b - Y a| ≤ C * 2^k) :
    let f := r-w
    bits k * f + (1-f)*P.entropy (cell X) -
      (3*P.avg (deficit P X Y k r C) + log 2 + 2*log (k+1) + (1-f)) ≤
      (uniform k).avg (fun m => P.entropy (observe X Y m)) -
        w * P.avg (fun a => bits (P.bucket (cell X) k a)) := by
  have hu := deficit_average (X := X) P hC hr hy
  have hc := mul_le_mul_of_nonneg_left ((P.bucket_mean (cell X) k).trans (window_count hx))
    (show 0 ≤ 1-(r-w) by linarith)
  dsimp only
  linarith

end QuarterGap
