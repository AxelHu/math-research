import AnalyticOverlaps.FieldReality

/-!
# Real analytic coordinates on a symmetric neighborhood
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function
open scoped ComplexConjugate

structure Coordinate (Ω : Set ℂ) (H : ℂ → ℂ) : Prop where
  domain : IsOpen Ω
  analytic : AnalyticOnNhd ℂ H Ω
  regular : ∀ z ∈ Ω, deriv H z ≠ 0
  injective : InjOn H Ω
  real : RealOn Ω H
  reflects : ∀ z ∈ Ω, (H z).im = 0 → z.im = 0

variable {Ω D : Set ℂ} {H F : ℂ → ℂ} {z : ℂ}

theorem Attractor.coordinate {b a ρ : ℝ} (h : Attractor Ω F b a ρ)
    (hc : IsPreconnected Ω) (hs : MapsTo conj Ω Ω) (hr : RealOn Ω F)
    (hi : InjOn F Ω) (hd : ∀ z ∈ Ω, deriv F z ≠ 0) :
    Coordinate Ω (koenigs F b a) := by
  have hH := h.coordinate_real hr
  have hu := h.coordinate_inj hi
  refine ⟨h.domain, h.coordinate_analytic, h.coordinate_regular hd, hu, hH, ?_⟩
  intro z hz he
  apply Complex.conj_eq_iff_im.mp
  exact hu (hs hz) hz ((hH.reflect h.coordinate_analytic h.domain hc hs h.center hz).trans
    (Complex.conj_eq_iff_im.mpr he))

namespace Coordinate

lemma image_open (h : Coordinate Ω H) (hd : D ⊆ Ω) (ho : IsOpen D) : IsOpen (H '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (h.analytic x (hd hx)).hasStrictDerivAt.map_nhds_eq (h.regular _ (hd hx))]
  rw [Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hx) (subset_preimage_image H D)

lemma inverse_analytic (h : Coordinate Ω H) : AnalyticOnNhd ℂ (invFunOn H Ω) (H '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (analyticAt_comp_iff_of_deriv_ne_zero (h.analytic x hx) (h.regular x hx)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := x)).congr
  filter_upwards [h.domain.mem_nhds hx] with y hy
  exact (h.injective.leftInvOn_invFunOn hy).symm

lemma inverse_real (h : Coordinate Ω H) : RealOn (H '' Ω) (invFunOn H Ω) := by
  rintro x ⟨z, hz, he⟩
  rw [← he, h.injective.leftInvOn_invFunOn hz]
  exact h.reflects z hz (by rw [he, Complex.ofReal_im])

lemma image_continuous (h : Coordinate Ω H) (hd : D ⊆ Ω) : ContinuousOn H D :=
  h.analytic.continuousOn.mono hd

lemma image_closure (h : Coordinate Ω H) (hc : IsCompact (closure D))
    (hd : closure D ⊆ Ω) : closure (H '' D) ⊆ H '' Ω := by
  apply Subset.trans _ (image_mono hd)
  exact closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn
    (h.image_continuous hd)).isClosed

lemma image_bounded (h : Coordinate Ω H) (hc : IsCompact (closure D))
    (hd : closure D ⊆ Ω) : Bornology.IsBounded (H '' D) :=
  (hc.image_of_continuousOn (h.image_continuous hd)).isBounded.subset
    (image_mono subset_closure)

end Coordinate
end AnalyticOverlaps.Field
