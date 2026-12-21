import CutOverlaps.FiniteDimension
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Elementary log estimates on a disk. Construct the normalized
logarithm by integrating the logarithmic derivative. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Zeros

variable {f h : ℂ → ℂ} {c z : ℂ} {r M : ℝ}

theorem logarithm (pos : 0 < r) (diff : DifferentiableOn ℂ f (ball c r))
    (live : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ ∀ z ∈ ball c r,
      HasDerivAt h (deriv f z / f z) z ∧ f z = Complex.exp (h z) * f c := by
  have ratio : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) :=
    (diff.deriv isOpen_ball).div diff live
  obtain ⟨h,hc,integrates⟩ := ratio.isExactOn_ball.with_val_at c 0
  let g := fun z : ℂ => f z * Complex.exp (-h z)
  have flat (z : ℂ) (hz : z ∈ ball c r) : HasDerivAt g 0 z := by
    have comp := (diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (integrates z hz).neg.cexp
    have nz := live z hz
    convert comp using 1
    field_simp
    ring
  have constant (z : ℂ) (hz : z ∈ ball c r) : g z = g c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun x hx => (flat x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (flat x hx).deriv) hz (mem_ball_self pos)
  refine ⟨h,hc,?_⟩
  intro z hz
  refine ⟨integrates z hz,?_⟩
  have eq := constant z hz
  simp only [g,hc,Complex.exp_zero,div_one,Complex.exp_neg,←div_eq_mul_inv] at eq
  exact ((div_eq_iff (Complex.exp_ne_zero _)).mp eq).trans (mul_comm _ _)

theorem centered_bound (pos : 0 < r) (size : 0 < M) (diff : DifferentiableOn ℂ h (ball c (2*r)))
    (base : h c = 0) (upper : ∀ z ∈ ball c (2*r), (h z).re ≤ M)
    (near : z ∈ closedBall c r) : ‖h z‖ ≤ 2*M := by
  let a := fun w : ℂ => h (w+c)
  have cov : MapsTo (fun w => w+c) (ball (0:ℂ) (2*r)) (ball c (2*r)) := by
    intro w hw
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hw
  have hd : DifferentiableOn ℂ a (ball 0 (2*r)) :=
    diff.comp (differentiableOn_id.add_const _) cov
  have hu : MapsTo a (ball 0 (2*r)) {x | x.re ≤ M} := fun _ hw => upper _ (cov hw)
  have hz := mem_closedBall.mp near
  rw [dist_eq_norm] at hz
  have low : ‖z-c‖ < 2*r := by linarith
  have est := Complex.borelCaratheodory_zero size hd hu (by positivity)
    (mem_ball_zero_iff.mpr low) (by simpa [a] using base)
  rw [show a (z-c) = h z by simp [a]] at est
  refine est.trans ((div_le_iff₀ (sub_pos.mpr low)).mpr ?_)
  exact mul_le_mul_of_nonneg_left (by linarith only [hz]) (by positivity)

end CutOverlaps.Zeros
