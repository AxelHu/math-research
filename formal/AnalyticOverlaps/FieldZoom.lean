import AnalyticOverlaps.FieldTranslation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp

/-!
# Normalizing a word followed by a small linear contraction

The outer map A need only have a bounded logarithmic derivative of
A' near zero. The chart estimates are uniform on a prescribed disk,
which can contain the full comparison tube.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Metric

def shrink (A : ℂ → ℂ) (u : ℂ) (z : ℂ) := A (u * z)
def normalize (F : ℂ → ℂ) (c : ℂ) (z : ℂ) := F z / c
def perturb (G W : ℂ → ℂ) (z : ℂ) := G z + W (G z)

/-- A relative derivative estimate before normalization. -/
structure Zoom (G : ℂ → ℂ) (R θ : ℝ) (c : ℂ) : Prop where
  radius : 0 < R
  nonneg : 0 ≤ θ
  small : 3 * θ ≤ 1 / 8
  scale : c ≠ 0
  analytic : AnalyticOnNhd ℂ G (closedBall 0 (2 * R))
  slope : ∀ z ∈ closedBall 0 (2 * R), ‖deriv G z / c - 1‖ ≤ θ

variable {A G W : ℂ → ℂ} {u c : ℂ} {R θ D : ℝ}

lemma zoom_shrink (hR : 0 < R) (hθ : 0 ≤ θ) (hsmall : 3 * θ ≤ 1 / 8)
    (hu : u ≠ 0) (hA : AnalyticOnNhd ℂ A (closedBall 0 (2 * R * ‖u‖)))
    (h0 : deriv A 0 ≠ 0) (hlog : LogControl (deriv A) 0 (2 * R * ‖u‖) D)
    (hsize : 2 * D * (2 * R * ‖u‖) ≤ θ) :
    Zoom (shrink A u) R θ (deriv A 0 * u) := by
  have him (z : ℂ) (hz : z ∈ closedBall 0 (2 * R)) :
      u * z ∈ closedBall 0 (2 * R * ‖u‖) := by
    rw [mem_closedBall_zero_iff, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)
  refine ⟨hR, hθ, hsmall, mul_ne_zero h0 hu, ?_, ?_⟩
  · exact hA.comp (analyticOnNhd_const.mul analyticOnNhd_id) (fun z hz => him z hz)
  intro z hz
  have hlin : HasDerivAt (fun x => u * x) u z := by
    simpa using (hasDerivAt_id' z).const_mul u
  have hd : HasDerivAt (shrink A u) (deriv A (u * z) * u) z :=
    (hA (u * z) (him z hz)).differentiableAt.hasDerivAt.comp z hlin
  rw [hd.deriv, mul_div_mul_right _ _ hu]
  exact hlog.relative hsize (by linarith) h0 (him z hz)

namespace Zoom

lemma slope_norm (h : Zoom G R θ c) {z : ℂ} (hz : z ∈ closedBall 0 (2 * R)) :
    ‖deriv G z / c‖ ≤ 2 := by
  have hn := norm_sub_norm_le (deriv G z / c) 1
  rw [norm_one] at hn
  linarith [h.small, h.slope z hz]

lemma image (h : Zoom G R θ c) :
    MapsTo G (closedBall 0 (2 * R)) (closedBall (G 0) (4 * R * ‖c‖)) := by
  have hb (z : ℂ) (hz : z ∈ closedBall 0 (2 * R)) : ‖deriv G z‖ ≤ 2 * ‖c‖ := by
    have hn := h.slope_norm hz
    rw [norm_div] at hn
    exact (div_le_iff₀ (norm_pos_iff.mpr h.scale)).mp hn
  intro z hz
  have h0 : (0 : ℂ) ∈ closedBall 0 (2 * R) := mem_closedBall_self (by linarith [h.radius])
  have hm := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (h.analytic y hy).differentiableAt) hb h0 hz
  rw [mem_closedBall, dist_eq_norm]
  rw [sub_zero] at hm
  apply hm.trans
  calc
    _ ≤ 2 * ‖c‖ * (2 * R) :=
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity)
    _ = _ := by ring

lemma analytic_normalize {S : Set ℂ} (h : AnalyticOnNhd ℂ G S) :
    AnalyticOnNhd ℂ (normalize G c) S := by
  rw [show normalize G c = (fun z => G z * c⁻¹) by
    funext z
    exact div_eq_mul_inv _ _]
  exact h.mul analyticOnNhd_const

lemma chart (h : Zoom G R θ c) : Chart (normalize G c) R (3 * θ) := by
  refine ⟨h.radius, by linarith [h.nonneg], h.small, analytic_normalize h.analytic, ?_⟩
  intro z hz
  have hd : HasDerivAt (normalize G c) (deriv G z / c) z :=
    (h.analytic z hz).differentiableAt.hasDerivAt.div_const c
  rw [hd.deriv]
  linarith [h.slope z hz, h.nonneg]

lemma perturbed_chart (h : Zoom G R θ c)
    (hw : LogControl W (G 0) (4 * R * ‖c‖) D)
    (hsmall : 2 * D * (4 * R * ‖c‖) ≤ θ) (hbase : ‖W (G 0)‖ ≤ 4 * R * ‖c‖) :
    Chart (normalize (perturb G W) c) R (3 * θ) := by
  have han : AnalyticOnNhd ℂ (perturb G W) (closedBall 0 (2 * R)) :=
    h.analytic.add (hw.analytic.comp h.analytic h.image)
  refine ⟨h.radius, by linarith [h.nonneg], h.small, analytic_normalize han, ?_⟩
  intro z hz
  have h₁ := (h.analytic z hz).differentiableAt.hasDerivAt
  have h₂ := (hw.analytic _ (h.image hz)).differentiableAt.hasDerivAt.comp z h₁
  have hd : HasDerivAt (normalize (perturb G W) c)
      ((deriv G z + deriv W (G z) * deriv G z) / c) z := (h₁.add h₂).div_const c
  have ht := hw.derivative hsmall (by linarith [h.small]) hbase (h.image hz)
  rw [hd.deriv, add_div, mul_div_assoc, add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hn := mul_le_mul ht (h.slope_norm hz) (norm_nonneg _) h.nonneg
  linarith [h.slope z hz]

end Zoom
end AnalyticOverlaps.Field
