import AnalyticOverlaps.FieldLift

/-!
# Inverse of a fixed word on its full image
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {F : ℂ → ℂ} {Ω : Set ℂ} {κ : ℝ}

lemma Branch.open_image (h : Branch Ω F) (ho : IsOpen Ω) : IsOpen (F '' Ω) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have he : ¬ (∀ᶠ z in 𝓝 x, F z = F x) := by
    intro hconst
    exact (h.frequently_ne hx) (hconst.mono fun _ hz => not_not.mpr hz)
  have hmap := (h.analytic x hx).eventually_constant_or_nhds_le_map_nhds.resolve_left he
  exact hmap (image_mem_map (ho.mem_nhds hx))

lemma LowerOn.image_inverse (h : LowerOn Ω F κ) (hκ : 0 < κ)
    (hF : Branch Ω F) (ho : IsOpen Ω) :
    AnalyticOnNhd ℂ (Function.invFunOn F Ω) (F '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.analytic_inverse hκ hF ho hx

lemma LowerOn.inverse_slope (h : LowerOn Ω F κ) (hκ : 0 < κ)
    (hF : Branch Ω F) (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) :
    deriv (Function.invFunOn F Ω) (F x) = inverseDerivative F x := by
  have hh := (h.analytic_inverse hκ hF ho hx).differentiableAt.hasDerivAt.comp x
    (hF.analytic x hx).differentiableAt.hasDerivAt
  have he : id =ᶠ[𝓝 x] Function.invFunOn F Ω ∘ F := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact ((h.injOn hκ).leftInvOn_invFunOn hz).symm
  have hp := (hh.congr_of_eventuallyEq he).unique (hasDerivAt_id x)
  unfold inverseDerivative
  exact eq_inv_of_mul_eq_one_left hp

end AnalyticOverlaps.Field
