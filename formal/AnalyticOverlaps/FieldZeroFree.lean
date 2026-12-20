import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic derivative on a zero-free disk

Integrate the logarithmic derivative, normalize at the center and
apply Borel–Carathéodory followed by Schwarz. We take a primitive
on the actual disk, so no global choice of a complex logarithm occurs.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric

variable {g : ℂ → ℂ} {r M : ℝ}

/-- A normalized holomorphic logarithm relative to the center. -/
theorem relative_log (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hn : ∀ z ∈ ball 0 r, g z ≠ 0) :
    ∃ H : ℂ → ℂ, H 0 = 0 ∧
      (∀ z ∈ ball 0 r, HasDerivAt H (deriv g z / g z) z) ∧
      (∀ z ∈ ball 0 r, g z = g 0 * Complex.exp (H z)) := by
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg hn
  obtain ⟨H, h₀, hH⟩ := hq.isExactOn_ball.with_val_at 0 0
  let f := fun z => g z * Complex.exp (-H z)
  have hd (z : ℂ) (hz : z ∈ ball 0 r) : HasDerivAt f 0 z := by
    have hf := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hH z hz).neg.cexp
    have he : deriv g z * Complex.exp (-H z) +
        g z * (Complex.exp (-H z) * -(deriv g z / g z)) = 0 := by
      have hne := hn z hz
      field_simp
      ring
    rw [← he]
    exact hf
  refine ⟨H, h₀, hH, ?_⟩
  intro z hz
  have he : f z = f 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hz (mem_ball_self hr)
  simp only [f, h₀, Complex.exp_zero, div_one, Complex.exp_neg,
    ← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

theorem zeroFree_center (hr : 0 < r) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 (6 * r)))
    (hn : ∀ z ∈ ball 0 (6 * r), g z ≠ 0)
    (hb : ∀ z ∈ ball 0 (6 * r), ‖g z‖ ≤ 1) (h₀ : -Real.log ‖g 0‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 3 * r) :
    ‖deriv g z‖ ≤ 8 * M / r * ‖g z‖ := by
  have hs : 0 < 6 * r := by positivity
  obtain ⟨H, he, hH, hv⟩ := relative_log hs hg hn
  have hd : DifferentiableOn ℂ H (ball 0 (6 * r)) :=
    fun x hx => (hH x hx).differentiableAt.differentiableWithinAt
  have hm : MapsTo H (ball 0 (6 * r)) {w | w.re ≤ M} := by
    intro x hx
    have hp := norm_pos_iff.mpr (hn _ (mem_ball_self hs))
    have hle := Real.log_nonpos (norm_nonneg _) (hb _ hx)
    rw [hv x hx, norm_mul, Complex.norm_exp, Real.log_mul hp.ne' (Real.exp_pos _).ne',
      Real.log_exp] at hle
    change (H x).re ≤ M
    linarith
  have hb' (x : ℂ) (hx : ‖x‖ ≤ 4 * r) : ‖H x‖ ≤ 4 * M := by
    have hx' : x ∈ ball (0 : ℂ) (6 * r) := mem_ball_zero_iff.mpr (by linarith)
    apply (Complex.borelCaratheodory_zero hM hd hm hs hx' he).trans
    rw [div_le_iff₀ (by linarith : 0 < 6 * r - ‖x‖)]
    nlinarith [mul_le_mul_of_nonneg_left hx hM.le]
  have hu (x : ℂ) (hx : x ∈ ball z r) : ‖x‖ ≤ 4 * r := by
    have hi := mem_ball.mp hx
    rw [dist_eq_norm] at hi
    linarith [norm_le_norm_sub_add x z]
  have hsub : ball z r ⊆ ball 0 (6 * r) :=
    fun x hx => mem_ball_zero_iff.mpr (by linarith [hu x hx])
  have hmap : MapsTo H (ball z r) (closedBall (H z) (8 * M)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [hb' x (hu x hx), hb' z (by linarith)])
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hsub) hmap hr
  have hz' := hsub (mem_ball_self hr)
  rw [(hH z hz').deriv, norm_div] at hbound
  exact (div_le_iff₀ (norm_pos_iff.mpr (hn z hz'))).mp hbound


/-- Transfer the estimate to a disk near an arbitrary distinguished
point x. Its location can depend on the function. -/
theorem zeroFree_disk (hr : 0 < r) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (closedBall 0 (32 * r)))
    (hn : ∀ z ∈ ball 0 (7 * r), g z ≠ 0)
    (hb : ∀ z ∈ closedBall 0 (32 * r), ‖g z‖ ≤ 1)
    {x : ℂ} (hx : ‖x‖ ≤ r) (h₀ : -Real.log ‖g x‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * r) :
    ‖deriv g z‖ ≤ 8 * M / r * ‖g z‖ := by
  let f := fun w => g (w + x)
  have hmap (w : ℂ) (hw : w ∈ ball 0 (6 * r)) : w + x ∈ ball (0 : ℂ) (7 * r) :=
    mem_ball_zero_iff.mpr ((norm_add_le w x).trans_lt (by linarith [mem_ball_zero_iff.mp hw]))
  have hsub : ball (0 : ℂ) (7 * r) ⊆ closedBall 0 (32 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hd : DifferentiableOn ℂ f (ball 0 (6 * r)) :=
    hg.comp ((differentiable_id.add_const x).differentiableOn) (fun w hw => hsub (hmap w hw))
  have hz' : ‖z - x‖ ≤ 3 * r := (norm_sub_le z x).trans (by linarith)
  have hest := zeroFree_center hr hM hd (fun w hw => hn _ (hmap w hw))
    (fun w hw => hb _ (hsub (hmap w hw))) (by simpa [f]) hz'
  have hzd : z ∈ ball (0 : ℂ) (32 * r) := mem_ball_zero_iff.mpr (by linarith)
  have hf : HasDerivAt f (deriv g z) (z - x) := by
    have hh : DifferentiableAt ℂ g (z - x + x) := by
      rw [sub_add_cancel]
      exact hg.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall)
    have hm : HasDerivAt f (deriv g (z - x + x) * 1) (z - x) :=
      hh.hasDerivAt.comp (z - x) ((hasDerivAt_id' (z - x)).add_const x)
    simpa only [sub_add_cancel, mul_one] using hm
  rw [hf.deriv] at hest
  simpa only [f, sub_add_cancel] using hest

end AnalyticOverlaps.Field
