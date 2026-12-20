import HolomorphicOverlaps.PlaneUniformEntry

/-!
# The normalized Koenigs coordinate on the entire domain
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω K : Set ℂ} {o μ : ℂ} {F : ℂ → ℂ}

theorem Regular.linearize (h : Regular Ω F) (hd : IsOpen Ω) (hc : IsPreconnected Ω)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hm : MapsTo F Ω K)
    (ho : o ∈ Ω) (hf : F o = o) (hdv : deriv F o = μ)
    (hl : ‖μ‖ < 1) (hi : InjOn F Ω) :
    ∃ H, Linearizer Ω F H o μ ∧ deriv H o = 1 := by
  obtain ⟨r, hr, hsub, ρ, ha⟩ := h.small_ball hd ho hf hdv hl
  obtain ⟨n, hn⟩ := h.uniform_entry hd hc hk hs hm ho hr ha
  let G := koenigs F o μ
  let H := fun z => (μ ^ n)⁻¹ * G (F^[n] z)
  have hμ := pow_ne_zero n ha.regular
  have hinj : InjOn (F^[n]) Ω := by
    clear hμ hn
    induction n with
    | zero => exact injOn_id _
    | succ m ih =>
      rw [iterate_succ']
      exact hi.comp ih (h.maps.iterate m)
  have hr' := h.iterates n
  have he : H =ᶠ[𝓝 o] G := by
    filter_upwards [ball_mem_nhds o hr] with z hz
    unfold H G
    rw [ha.orbit_coordinate hz, inv_mul_cancel_left₀ hμ]
  have hg : AnalyticOnNhd ℂ G (ball o r) := ha.coordinate_analytic
  have hdg := ha.coordinate_regular (fun z hz => h.noncritical z (hsub hz))
  refine ⟨H, ⟨⟨hd, analyticOnNhd_const.mul (hg.comp hr'.analytic hn), ?_, ?_⟩,
    ho, he.eq_of_nhds.trans ha.coordinate_center, ?_⟩, he.deriv_eq.trans ha.normalized⟩
  · intro z hz
    have hd' := (hg _ (hn hz)).differentiableAt.hasDerivAt.comp z
      (hr'.analytic z hz).differentiableAt.hasDerivAt
    have he' : deriv H z = _ := (hd'.const_mul ((μ ^ n)⁻¹)).deriv
    rw [he']
    exact mul_ne_zero (inv_ne_zero hμ) (mul_ne_zero (hdg _ (hn hz)) (hr'.noncritical _ hz))
  · intro x hx y hy hxy
    exact hinj hx hy (ha.coordinate_inj (hi.mono hsub) (hn hx) (hn hy)
      (mul_left_cancel₀ (inv_ne_zero hμ) hxy))
  · intro z hz
    unfold H G
    rw [← iterate_succ_apply F n z, iterate_succ_apply', ha.linearizes (hn hz)]
    ring

end HolomorphicOverlaps
