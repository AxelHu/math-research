import CutOverlaps.FiniteDimension
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

/-! Remove one zero from a disk. At its center, comparison with
the outer boundary improves the growth budget by a factor of
at least three. Repetition counts multiplicities automatically. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Zeros

variable {f g : ℂ → ℂ} {c z w : ℂ} {r M : ℝ}

theorem factor_out (zero : f w = 0) :
    f = fun z => (z-w)*dslope f w z := by
  funext z
  simpa only [smul_eq_mul,zero,sub_zero] using (sub_smul_dslope f w z).symm

theorem factored_norm (eq : f = fun z => (z-w)*g z) (z : ℂ) :
    ‖f z‖ = dist z w * ‖g z‖ := by
  rw [eq,norm_mul,dist_eq_norm]

theorem factored_log (eq : f = fun z => (z-w)*g z)
    (diff : DifferentiableAt ℂ g z) (nz : g z ≠ 0) (away : z ≠ w) :
    deriv f z / f z = (z-w)⁻¹ + deriv g z / g z := by
  have h := ((hasDerivAt_id' z).sub_const w).mul diff.hasDerivAt
  have hd : HasDerivAt f (1 * g z + (z-w) * deriv g z) z := by
    rw [eq]
    exact h
  rw [hd.deriv,eq]
  dsimp only
  have notzero := sub_ne_zero.mpr away
  field_simp

theorem outer_ring {R : ℝ} (h : z ∈ frontier (closedBall c R)) :
    dist z c = R := by
  have bound := h.1
  rw [isClosed_closedBall.closure_eq] at bound
  refine (mem_closedBall.mp bound).eq_of_not_lt ?_
  intro smaller
  exact h.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr smaller)) ball_subset_closedBall))

theorem peel_boundary (pos : 0 < r) (size : 0 ≤ M)
    (factors : f = fun z => (z-w)*g z) (hw : w ∈ ball c (8*r))
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ M*‖f c‖)
    (hz : z ∈ frontier (closedBall c (32*r))) :
    ‖g z‖ ≤ M*‖g c‖/3 := by
  have far := outer_ring hz
  have lo : 24*r ≤ dist z w := by
    linarith only [dist_triangle z w c,far,mem_ball.mp hw]
  have hi : dist c w ≤ 8*r := (dist_comm c w).le.trans (mem_ball.mp hw).le
  have cmp := growth z (mem_closedBall.mpr far.le)
  rw [factored_norm factors z,factored_norm factors c] at cmp
  have e := (mul_le_mul_of_nonneg_right lo (norm_nonneg _)).trans (cmp.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) size))
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [e]

theorem peel (pos : 0 < r) (size : 0 ≤ M)
    (diff : DifferentiableOn ℂ f (closedBall c (32*r)))
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ M*‖f c‖)
    (hw : w ∈ ball c (8*r)) (zero : f w = 0) :
    ∃ g : ℂ → ℂ, f = (fun z => (z-w)*g z) ∧
      DifferentiableOn ℂ g (closedBall c (32*r)) ∧
      ∀ y ∈ closedBall c (32*r), 3*‖g y‖ ≤ M*‖g c‖ := by
  have small := mem_ball.mp hw
  have region : closedBall c (32*r) ∈ 𝓝 w :=
    mem_of_superset (isOpen_ball.mem_nhds
      (mem_ball.mpr (show dist w c < 32*r by linarith only [small,pos]))) ball_subset_closedBall
  have d := (Complex.differentiableOn_dslope region).mpr diff
  refine ⟨dslope f w,factor_out zero,d,?_⟩
  intro y hy
  have bound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    (isClosed_closedBall.diffContOnCl_iff.mpr d)
    (fun _ hz => peel_boundary pos size (factor_out zero) hw growth hz) (subset_closure hy)
  linarith only [bound]

end CutOverlaps.Zeros
