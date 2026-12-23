import CutOverlaps.HistoryDiskTagRate

/-! In comparing two marked cylinders the derivatives of both
outer maps may be very small. A relative Cauchy estimate allows
the larger normalization to be replaced by the right derivative. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

variable {α β x y γ : ℂ} {δ : ℝ}

theorem rel_max (small : δ ≤ 1/2) (rel : ‖a-b‖ ≤ δ*max ‖a‖ ‖b‖) :
    max ‖a‖ ‖b‖ ≤ 2*‖b‖ := by
  have reduce : δ*max ‖a‖ ‖b‖ ≤ 1/2*max ‖a‖ ‖b‖ :=
    mul_le_mul_of_nonneg_right small (le_max_of_le_left (norm_nonneg _))
  have : max ‖a‖ ‖b‖ ≤ ‖a-b‖ + ‖b‖ :=
    max_le (norm_le_norm_sub_add _ _) (le_add_of_nonneg_left (norm_nonneg _))
  linarith

theorem outer_derivatives (pos : 0 < δ) (small : δ ≤ 1/2)
    (pg : 0 < ‖γ‖) (px : 0 < ‖x‖) (tag : ‖x-y‖ ≤ δ*‖x‖)
    (rel : ‖α*(γ*x) - β*(γ*y)‖ ≤ δ*max ‖α*(γ*x)‖ ‖β*(γ*y)‖) :
    ‖α-β‖ ≤ 5*δ*‖β‖ := by
  have mx := rel_max small rel
  have ny : ‖y‖ ≤ 2*‖x‖ := by
    have j := norm_le_norm_add_norm_sub x y
    linarith [mul_le_mul_of_nonneg_right small px.le]
  have up := rel.trans (mul_le_mul_of_nonneg_left mx pos.le)
  rw [norm_mul β,norm_mul γ] at up
  apply le_of_mul_le_mul_right _ (mul_pos pg px)
  rw [←norm_mul,←norm_mul,show (α-β)*(γ*x) = α*(γ*x)-β*(γ*y)+β*(γ*(y-x)) by ring]
  refine (norm_add_le _ _).trans (le_trans (add_le_add up le_rfl) ?_)
  rw [norm_mul β (γ*(y-x)),norm_mul γ (y-x),norm_sub_rev y]
  calc
    _ ≤ δ*(2*(‖β‖*(‖γ‖*(2*‖x‖)))) + ‖β‖*(‖γ‖*(δ*‖x‖)) := by gcongr
    _ = _ := by rw [norm_mul]; ring

theorem derivative_close (pg : 0 < ‖γ‖)
    (pay : 2*ε/R ≤ δ*‖γ‖) (df : DifferentiableAt ℂ f 0)
    (dg : DifferentiableAt ℂ g 0)
    (h : Bound (fun z => f (γ*z) - g (γ*z)) 0 R (ε*max ‖deriv f 0‖ ‖deriv g 0‖)) :
    ‖deriv f 0-deriv g 0‖ ≤ δ*max ‖deriv f 0‖ ‖deriv g 0‖ := by
  have d : HasDerivAt (fun z : ℂ => γ*z) γ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul γ
  have ds (f : ℂ → ℂ) (df : DifferentiableAt ℂ f 0) :
      HasDerivAt (fun z => f (γ*z)) (deriv f 0*γ) 0 :=
    HasDerivAt.comp (h₂ := f) (h := fun z => γ*z) 0 (by simpa using df.hasDerivAt) d
  have dfg : HasDerivAt (fun z => f (γ*z)-g (γ*z)) ((deriv f 0-deriv g 0)*γ) 0 := by
    rw [sub_mul]
    exact (ds f df).sub (ds g dg)
  have b := h.derivative.center
  rw [dslope_same,dfg.deriv,norm_mul] at b
  apply le_of_mul_le_mul_right _ pg
  refine b.trans ?_
  have nn : 0 ≤ max ‖deriv f 0‖ ‖deriv g 0‖ := le_max_of_le_left (norm_nonneg _)
  linear_combination (max ‖deriv f 0‖ ‖deriv g 0‖) * pay

end CutOverlaps.History.Disks
