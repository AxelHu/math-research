import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing a zero and keeping the outer bound

At every removed zero a fixed rescaling doubles the value at
the observation point. The maximum principle keeps the new function
bounded by one. Repetitions are permitted, so multiplicities require
no separate elementary divisor theory.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

structure DiskBound (f : ℂ → ℂ) (r : ℝ) : Prop where
  radius : 0 < r
  diff : DifferentiableOn ℂ f (closedBall 0 (32 * r))
  bound : ∀ z ∈ closedBall 0 (32 * r), ‖f z‖ ≤ 1

def peel (f : ℂ → ℂ) (r : ℝ) (a z : ℂ) := dslope f a z * ((16 * r : ℝ) : ℂ)

variable {f : ℂ → ℂ} {r : ℝ} {a x z : ℂ}

lemma peel_identity (ha : f a = 0) (z : ℂ) :
    (z - a) * peel f r a z = f z * ((16 * r : ℝ) : ℂ) := by
  unfold peel
  have hv := sub_smul_dslope f a z
  rw [smul_eq_mul, ha, sub_zero] at hv
  rw [← mul_assoc, hv]

lemma peel_norm (hr : 0 < r) (ha : f a = 0) (z : ℂ) :
    ‖z - a‖ * ‖peel f r a z‖ = ‖f z‖ * (16 * r) := by
  rw [← norm_mul, peel_identity ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

namespace DiskBound

lemma inner (h : DiskBound f r) (hz : ‖z‖ ≤ 7 * r) : z ∈ closedBall (0 : ℂ) (32 * r) :=
  mem_closedBall_zero_iff.mpr (by linarith [h.radius])

lemma remove (h : DiskBound f r) (ha : f a = 0) (hs : a ∈ ball 0 (7 * r)) :
    DiskBound (peel f r a) r := by
  have hr := h.radius
  have has := mem_ball_zero_iff.mp hs
  have hsub : closedBall (0 : ℂ) (32 * r) ∈ 𝓝 a :=
    mem_of_superset (isOpen_ball.mem_nhds hs) (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
  have hd : DifferentiableOn ℂ (peel f r a) (closedBall 0 (32 * r)) :=
    ((Complex.differentiableOn_dslope hsub).mpr h.diff).mul_const _
  refine ⟨hr, hd, ?_⟩
  intro z hz
  have hpos : 0 < 32 * r := by positivity
  have hcl : z ∈ closure (ball (0 : ℂ) (32 * r)) := by rwa [closure_ball _ hpos.ne']
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball Subset.rfl) ?_ hcl
  intro w hw
  rw [frontier_ball _ hpos.ne', mem_sphere, dist_zero_right] at hw
  have hb := h.bound w (mem_closedBall_zero_iff.mpr hw.le)
  have hl : 16 * r ≤ ‖w - a‖ := by linarith [norm_le_norm_sub_add w a]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * r)
  calc
    _ ≤ ‖w - a‖ * ‖peel f r a w‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = _ := peel_norm hr ha w
    _ ≤ 16 * r * 1 := by nlinarith

lemma doubled (h : DiskBound f r) (ha : f a = 0) (hs : a ∈ ball 0 (7 * r))
    (hx : ‖x‖ ≤ r) : 2 * ‖f x‖ ≤ ‖peel f r a x‖ := by
  have hr := h.radius
  have hdist : ‖x - a‖ ≤ 8 * r :=
    (norm_sub_le x a).trans (by linarith [mem_ball_zero_iff.mp hs])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * r)
  calc
    _ = ‖f x‖ * (16 * r) := by ring
    _ = _ := (peel_norm hr ha x).symm
    _ ≤ 8 * r * ‖peel f r a x‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)

lemma diffAt (h : DiskBound f r) (hz : ‖z‖ ≤ 2 * r) : DifferentiableAt ℂ f z := by
  have hm : z ∈ ball (0 : ℂ) (32 * r) := mem_ball_zero_iff.mpr (by linarith [h.radius])
  exact h.diff.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hm) ball_subset_closedBall)

lemma restore (h : DiskBound f r) (ha : f a = 0) (hs : a ∈ ball 0 (7 * r))
    (hz : ‖z‖ ≤ 2 * r) {ε D : ℝ} (he : 0 < ε) (ha' : ε ≤ dist z a)
    (hne : peel f r a z ≠ 0) (hd : ‖deriv (peel f r a) z‖ ≤ D * ‖peel f r a z‖) :
    f z ≠ 0 ∧ ‖deriv f z‖ ≤ (1 / ε + D) * ‖f z‖ := by
  have hr := h.radius
  rw [dist_eq_norm] at ha'
  have hv := (h.remove ha hs).diffAt hz
  have heq : (fun u => f u * ((16 * r : ℝ) : ℂ)) =
      fun u => (u - a) * peel f r a u := funext fun u => (peel_identity ha u).symm
  have hdf := (h.diffAt hz).hasDerivAt.mul_const ((16 * r : ℝ) : ℂ)
  rw [heq] at hdf
  have hder := hdf.unique (((hasDerivAt_id' z).sub_const a).mul hv.hasDerivAt)
  rw [one_mul] at hder
  constructor
  · intro hzero
    have hneq := mul_ne_zero (norm_pos_iff.mp (he.trans_le ha')) hne
    rw [peel_identity ha, hzero, zero_mul] at hneq
    exact hneq rfl
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 16 * r)
  have hfrac : 1 ≤ 1 / ε * ‖z - a‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ he, one_mul]
    exact ha'
  calc
    ‖deriv f z‖ * (16 * r) = ‖deriv f z * ((16 * r : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ ‖peel f r a z‖ + ‖z - a‖ * ‖deriv (peel f r a) z‖ := by
      rw [hder, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 / ε * ‖z - a‖ * ‖peel f r a z‖ + ‖z - a‖ * (D * ‖peel f r a z‖) :=
      add_le_add (le_mul_of_one_le_left (norm_nonneg _) hfrac)
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ = (1 / ε + D) * ‖f z‖ * (16 * r) := by
      rw [mul_assoc (1 / ε + D), ← peel_norm hr ha z]
      ring

end DiskBound
end AnalyticOverlaps.Field
