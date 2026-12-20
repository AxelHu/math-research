import AnalyticOverlaps.FieldOscillation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Analytic inversion on a fixed disk

Once the derivative has been divided by the central scale, compact
control by 1/8 gives injectivity and room for an inverse. An explicit
fixed-point argument produces the preimage. The inverse is taken
only on the original closed disk, and is analytic at the image of
every interior point.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Function Filter Topology Metric
open scoped NNReal

structure Chart (F : ℂ → ℂ) (R ε : ℝ) : Prop where
  radius : 0 < R
  nonneg : 0 ≤ ε
  small : ε ≤ 1 / 8
  analytic : AnalyticOnNhd ℂ F (closedBall 0 (2 * R))
  estimate : ∀ z ∈ closedBall 0 (2 * R), ‖deriv F z - 1‖ ≤ ε

def chartInv (F : ℂ → ℂ) (R : ℝ) := invFunOn F (closedBall 0 (2 * R))

variable {F : ℂ → ℂ} {R ε : ℝ}

namespace Chart

lemma enlarge (h : Chart F R ε) {x : ℂ} (hx : x ∈ closedBall 0 R) :
    x ∈ closedBall 0 (2 * R) :=
  closedBall_subset_closedBall (by linarith [h.radius]) hx

lemma noncritical (h : Chart F R ε) {x : ℂ} (hx : x ∈ closedBall 0 (2 * R)) :
    deriv F x ≠ 0 := by
  intro he
  have ht := (h.estimate x hx).trans h.small
  rw [he, zero_sub, norm_neg, norm_one] at ht
  norm_num at ht

lemma defect (h : Chart F R ε) {x y : ℂ}
    (hx : x ∈ closedBall 0 (2 * R)) (hy : y ∈ closedBall 0 (2 * R)) :
    ‖(x - F x) - (y - F y)‖ ≤ ε * ‖x - y‖ := by
  let g := fun z : ℂ => z - F z
  have hd (z : ℂ) (hz : z ∈ closedBall 0 (2 * R)) :
      HasDerivAt g (1 - deriv F z) z :=
    (hasDerivAt_id' z).sub (h.analytic z hz).differentiableAt.hasDerivAt
  apply (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (f := g) (fun z hz => (hd z hz).differentiableAt) _ hy hx
  intro z hz
  rw [(hd z hz).deriv, norm_sub_rev]
  exact h.estimate z hz

lemma injOn (h : Chart F R ε) : InjOn F (closedBall 0 (2 * R)) := by
  intro x hx y hy he
  have hm := h.defect hx hy
  rw [he, sub_sub_sub_cancel_right] at hm
  have hb := mul_le_mul_of_nonneg_right h.small (norm_nonneg (x - y))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))

lemma analytic_inverse (h : Chart F R ε) {x : ℂ} (hx : x ∈ ball 0 (2 * R)) :
    AnalyticAt ℂ (chartInv F R) (F x) := by
  have hc := ball_subset_closedBall hx
  apply (analyticAt_comp_iff_of_deriv_ne_zero (h.analytic x hc) (h.noncritical hc)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := x)).congr
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  exact (h.injOn.leftInvOn_invFunOn hy).symm

/-- A uniform amount of space is available in the image, even when
the chart itself has a large additive constant. -/
lemma preimage (h : Chart F R ε) {z w : ℂ} (hz : z ∈ closedBall 0 R)
    (hw : ‖w - F z‖ ≤ R / 4) :
    chartInv F R w ∈ ball 0 (2 * R) ∧ F (chartInv F R w) = w := by
  let S := closedBall (0 : ℂ) (2 * R)
  let T := fun x : ℂ => x - F x + w
  have hdist {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
      ‖T x - T y‖ ≤ ε * ‖x - y‖ := by
    dsimp [T]
    rw [add_sub_add_right_eq_sub]
    exact h.defect hx hy
  have hTz : ‖T z - z‖ ≤ R / 4 := by
    rw [show T z - z = w - F z by dsimp [T]; ring]
    exact hw
  have hinside {x : ℂ} (hx : x ∈ S) : T x ∈ ball 0 (2 * R) := by
    have hxz : ‖x - z‖ ≤ 3 * R := by
      linarith [norm_sub_le x z, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hz]
    have htx := (hdist hx (h.enlarge hz)).trans
      (mul_le_mul h.small hxz (norm_nonneg _) (by norm_num))
    rw [mem_ball, dist_zero_right]
    linarith [h.radius, mem_closedBall_zero_iff.mp hz, norm_sub_norm_le (T x) (T z),
      norm_sub_norm_le (T z) z]
  have hm : MapsTo T S S := fun _ hx => ball_subset_closedBall (hinside hx)
  let q : ℝ≥0 := ⟨ε, h.nonneg⟩
  have hlip : LipschitzOnWith q T S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hdist hx hy
  have hcon : ContractingWith q (hm.restrict T S S) :=
    ⟨show ε < 1 by linarith [h.small], fun x y => hlip x.property y.property⟩
  obtain ⟨u, hu, hp, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hcon (h.enlarge hz) (edist_ne_top _ _)
  have hi := hinside hu
  rw [hp.eq] at hi
  have heq : F u = w := by
    have hfix : u - F u + w = u := hp.eq
    calc
      _ = u - (u - F u + w) + w := by ring
      _ = w := by rw [hfix]; ring
  rw [← heq, chartInv, h.injOn.leftInvOn_invFunOn hu]
  exact ⟨hi, rfl⟩

end Chart
end AnalyticOverlaps.Field
