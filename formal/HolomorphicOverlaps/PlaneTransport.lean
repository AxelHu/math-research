import HolomorphicOverlaps.PlaneQuadratic

/-!
# Transport of a complex infinitesimal motion by a fixed univalent map

The two points in a divided difference may coincide. The limiting
slope is obtained on the open image, without a prescribed inverse
Lipschitz constant or a common global inverse chart.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology Metric Function

variable {Ω K : Set ℂ} {F W : ℂ → ℂ} {U : MapSeq} {T : ℕ → ℂ}

lemma Regular.image_open (hf : Regular Ω F) (ho : IsOpen Ω) : IsOpen (F '' Ω) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have he : ¬ (∀ᶠ z in 𝓝 x, F z = F x) := by
    intro h
    have hc : F =ᶠ[𝓝 x] fun _ => F x := h
    exact hf.noncritical x hx (hc.deriv_eq.trans (deriv_const _ _))
  have hmap := (hf.analytic _ hx).eventually_constant_or_nhds_le_map_nhds.resolve_left he
  exact hmap (image_mem_map (ho.mem_nhds hx))

lemma Regular.inverse (hf : Regular Ω F) (ho : IsOpen Ω) (hi : InjOn F Ω) :
    AnalyticOnNhd ℂ (invFunOn F Ω) (F '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (analyticAt_comp_iff_of_deriv_ne_zero (hf.analytic x hx) (hf.noncritical x hx)).mp
  apply (analyticAt_id (𝕜 := ℂ) (z := x)).congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (hi.leftInvOn_invFunOn hy).symm

lemma Regular.inverse_slope (hf : Regular Ω F) (ho : IsOpen Ω) (hi : InjOn F Ω)
    {z : ℂ} (hz : z ∈ Ω) : deriv (invFunOn F Ω) (F z) = inverseDerivative F z := by
  have hh := (hf.inverse ho hi _ (mem_image_of_mem F hz)).differentiableAt.hasDerivAt.comp z
    (hf.analytic _ hz).differentiableAt.hasDerivAt
  have he : id =ᶠ[𝓝 z] invFunOn F Ω ∘ F := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (hi.leftInvOn_invFunOn hy).symm
  exact eq_inv_of_mul_eq_one_left ((hh.congr_of_eventuallyEq he).unique (hasDerivAt_id z))

lemma Regular.transport_exact (hf : Regular Ω F) (ho : IsOpen Ω) (hi : InjOn F Ω)
    (h : Tangent Ω U T W) (hc : IsCompact K) (hk : K ⊆ Ω) :
    ∀ᶠ j : ℕ in atTop, AnalyticOnNhd ℂ (conjugated Ω F U j) K ∧
      MapsTo (conjugated Ω F U j) K Ω ∧
      ∀ z ∈ K, F (conjugated Ω F U j z) = U j (F z) := by
  have hK := hc.image_of_continuousOn (hf.analytic.continuousOn.mono hk)
  have hs : F '' K ⊆ Ω := image_subset_iff.mpr fun _ hz => hf.maps (hk hz)
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open (hf.image_open ho) (image_mono hk)
  filter_upwards [h.eventual_displacement ho hK hs (half_pos hr), h.analytic _ hK hs]
    with j hj ha
  have hm : MapsTo (U j ∘ F) K (F '' Ω) := by
    intro z hz
    apply hsub
    refine mem_thickening_iff.mpr ⟨F z, mem_image_of_mem _ hz, ?_⟩
    rw [comp_apply, dist_eq_norm]
    exact (hj _ (mem_image_of_mem _ hz)).trans_lt (half_lt_self hr)
  have he (z : ℂ) (hz : z ∈ K) : conjugated Ω F U j z ∈ Ω ∧
      F (conjugated Ω F U j z) = U j (F z) := by
    obtain ⟨a, ha', hv⟩ := hm hz
    rw [comp_apply] at hv
    rw [conjugated, ← hv, hi.leftInvOn_invFunOn ha']
    exact ⟨ha', rfl⟩
  exact ⟨(hf.inverse ho hi).comp (ha.comp (hf.analytic.mono hk)
    (fun _ hz => mem_image_of_mem _ hz)) hm, fun z hz => (he z hz).1, fun z hz => (he z hz).2⟩

theorem Regular.transport (hf : Regular Ω F) (ho : IsOpen Ω) (hi : InjOn F Ω)
    (h : Tangent Ω U T W) : Tangent Ω (conjugated Ω F U) T (pullback F W) := by
  refine ⟨h.small, h.nonzero, fun K hc hk =>
    (hf.transport_exact ho hi h hc hk).mono fun _ hj => hj.1, ?_⟩
  have ha : AnalyticOnNhd ℂ (pullback F W) Ω :=
    ((h.normalized ho).analytic.comp hf.analytic hf.maps).mul hf.reciprocal
  apply localLimit_of_joint ho ha
  intro x hx
  have ht : Tendsto (fun p : ℕ × ℂ => F p.2) (moving x) (𝓝 (F x)) :=
    (hf.analytic _ hx).continuousAt.tendsto.comp tendsto_snd
  have hp : Tendsto (fun p : ℕ × ℂ => (p.1, F p.2)) (moving x) (moving (F x)) :=
    tendsto_fst.prodMk ht
  have hv := ((h.normalized ho).joint ho (hf.maps hx)).comp hp
  have hw : Tendsto (fun p : ℕ × ℂ => U p.1 (F p.2)) (moving x) (𝓝 (F x)) :=
    ((h.identity ho).joint ho (hf.maps hx)).comp hp
  have hd := fixed_dslope_tendsto (hf.inverse ho hi) (hf.image_open ho)
    (mem_image_of_mem F hx) ht hw
  rw [hf.inverse_slope ho hi hx] at hd
  refine (hv.mul hd).congr' ?_
  filter_upwards [(show Tendsto Prod.snd (moving x) (𝓝 x) from tendsto_snd).eventually
    (ho.mem_nhds hx)] with p hp'
  simp only [comp_apply, velocity, conjugated]
  rw [div_mul_eq_mul_div, ← smul_eq_mul, sub_smul_dslope, hi.leftInvOn_invFunOn hp']

end HolomorphicOverlaps
