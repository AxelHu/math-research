import HolomorphicOverlaps.PlaneFast

/-!
# Holomorphic changes of coordinate on a plane domain
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field
open Set Metric Filter Topology Function

structure ConformalMap (Ω : Set ℂ) (H : ℂ → ℂ) : Prop where
  domain : IsOpen Ω
  analytic : AnalyticOnNhd ℂ H Ω
  regular : ∀ z ∈ Ω, deriv H z ≠ 0
  injective : InjOn H Ω

variable {Ω D : Set ℂ} {H F : ℂ → ℂ} {z : ℂ}

namespace ConformalMap

lemma image_open (h : ConformalMap Ω H) (hd : D ⊆ Ω) (ho : IsOpen D) : IsOpen (H '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (h.analytic x (hd hx)).hasStrictDerivAt.map_nhds_eq (h.regular _ (hd hx))]
  rw [Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hx) (subset_preimage_image H D)

lemma inverse_analytic (h : ConformalMap Ω H) : AnalyticOnNhd ℂ (invFunOn H Ω) (H '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (analyticAt_comp_iff_of_deriv_ne_zero (h.analytic x hx) (h.regular x hx)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := x)).congr
  filter_upwards [h.domain.mem_nhds hx] with y hy
  exact (h.injective.leftInvOn_invFunOn hy).symm

lemma image_continuous (h : ConformalMap Ω H) (hd : D ⊆ Ω) : ContinuousOn H D :=
  h.analytic.continuousOn.mono hd

lemma image_closure (h : ConformalMap Ω H) (hc : IsCompact (closure D))
    (hd : closure D ⊆ Ω) : closure (H '' D) ⊆ H '' Ω := by
  apply Subset.trans _ (image_mono hd)
  exact closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn
    (h.image_continuous hd)).isClosed

lemma image_bounded (h : ConformalMap Ω H) (hc : IsCompact (closure D))
    (hd : closure D ⊆ Ω) : Bornology.IsBounded (H '' D) :=
  (hc.image_of_continuousOn (h.image_continuous hd)).isBounded.subset
    (image_mono subset_closure)

end ConformalMap
end HolomorphicOverlaps
