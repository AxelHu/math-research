import AnalyticOverlaps.FieldReflection
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Uniform lifting of a close comparison

A noncritical word with a lower Lipschitz bound admits the required
inverse on the image of every sufficiently close word. All comparisons
take place through one and the same inverse branch.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

def LowerOn (Ω : Set ℂ) (F : ℂ → ℂ) (κ : ℝ) : Prop :=
  ∀ z ∈ Ω, ∀ y ∈ Ω, κ * ‖z - y‖ ≤ ‖F z - F y‖

variable {Ω : Set ℂ} {F H : ℂ → ℂ} {κ r : ℝ}

lemma LowerOn.injOn (h : LowerOn Ω F κ) (hp : 0 < κ) : InjOn F Ω := by
  intro z hz y hy he
  have hv := h _ hz _ hy
  rw [he, sub_self, norm_zero] at hv
  by_contra hne
  exact not_lt.mpr hv (mul_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

lemma LowerOn.analytic_inverse (h : LowerOn Ω F κ) (hp : 0 < κ)
    (hF : Branch Ω F) (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) :
    AnalyticAt ℂ (Function.invFunOn F Ω) (F x) := by
  apply (analyticAt_comp_iff_of_deriv_ne_zero (hF.analytic x hx) (hF.noncritical x hx)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := x)).congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact ((h.injOn hp).leftInvOn_invFunOn hy).symm

lemma Branch.frequently_ne (h : Branch Ω F) {x : ℂ} (hx : x ∈ Ω) :
    ∃ᶠ z in 𝓝 x, F z ≠ F x := by
  by_contra! he
  have hc : F =ᶠ[𝓝 x] (fun _ => F x) := he
  exact h.noncritical _ hx (hc.deriv_eq.trans (deriv_const _ _))

lemma LowerOn.lift (h : LowerOn Ω F κ) (hp : 0 < κ)
    (hF : Branch Ω F) (hr : 0 < r) (hΩ : closedBall (0 : ℂ) (64 * r) ⊆ Ω)
    {x w : ℂ} (hx : x ∈ closedBall 0 (32 * r))
    (hw : ‖w - F x‖ ≤ κ * (4 * r)) :
    ∃ z ∈ ball (0 : ℂ) (64 * r), F z = w := by
  have hs : closedBall x (16 * r) ⊆ ball (0 : ℂ) (64 * r) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    exact mem_ball_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp hx, norm_le_norm_sub_add y x])
  have hsub := hs.trans (ball_subset_closedBall.trans hΩ)
  have hx' := hsub (mem_closedBall_self (by positivity))
  have hd : DiffContOnCl ℂ F (ball x (16 * r)) :=
    (hF.analytic.differentiableOn).diffContOnCl_ball hsub
  have hb (z : ℂ) (hz : z ∈ sphere x (16 * r)) : κ * (16 * r) ≤ ‖F z - F x‖ := by
    have hl := h z (hsub (sphere_subset_closedBall hz)) x hx'
    rwa [← dist_eq_norm, mem_sphere.mp hz] at hl
  have hw' : w ∈ ball (F x) (κ * (16 * r) / 2) := by
    rw [mem_ball, dist_eq_norm]
    nlinarith
  obtain ⟨z, hz, heq⟩ := hd.ball_subset_image_closedBall (by positivity) hb
    (hF.frequently_ne hx') hw'
  exact ⟨z, hs hz, heq⟩

end AnalyticOverlaps.Field
