import RealMultipliers.Fixed

/-! The converse direction. Tangency follows from a ratio of secants,
without assuming differentiability of the inverse parameter. -/
noncomputable section
open Filter Set Topology Function
namespace RealMultipliers

variable {Ω Γ : Set ℂ} {T : Set (ℂ → ℂ)} {f : ℂ → ℂ} {p : ℂ}

theorem real_secants {g γ : ℝ → ℂ} {t u v : ℝ}
    (ht : g t = γ t) (hu : g u = γ v) :
    (slope g t u / slope γ t v).im = 0 := by
  rw [slope_def_module, slope_def_module, ht, hu]
  change (((u - t)⁻¹ • (γ v - γ t)) / ((v - t)⁻¹ • (γ v - γ t))).im = 0
  rw [Complex.real_smul, Complex.real_smul]
  by_cases h : γ v - γ t = 0
  · simp [h]
  · rw [mul_div_mul_right _ _ h, ← Complex.ofReal_div, Complex.ofReal_im]

theorem tangent (F : Embeds Ω f) (hΓ : RegularCurve Γ)
    (sub : Γ ⊆ Ω) (hm : MapsTo f Γ Γ) (hp : p ∈ Γ) (hfix : f p = p) :
    (deriv f p).im = 0 := by
  obtain ⟨V, l, r, γ, ρ, hV, hpV, _, hγ, hdγ, he, hρ, hleft⟩ := hΓ _ hp
  have hpt : p ∈ γ '' Ioo l r := he.symm ▸ (show p ∈ Γ ∩ V from ⟨hp, hpV⟩)
  obtain ⟨t, ht, rfl⟩ := hpt
  let g := f ∘ γ
  let σ := ρ ∘ g
  have eg : g t = γ t := hfix
  have es : σ t = t := (congrArg ρ eg).trans (hleft ht)
  have hs : HasDerivAt g (deriv f (γ t) * deriv γ t) t :=
    (F.hol _ (sub hp)).differentiableAt.hasDerivAt.comp t
      (hγ t ht).differentiableAt.hasDerivAt
  have hgV : g t ∈ V := eg.symm ▸ hpV
  have hc : ContinuousAt σ t :=
    (hρ.continuousAt (hV.mem_nhds hgV)).comp hs.continuousAt
  have hlocal : ∀ᶠ u in 𝓝 t, g u = γ (σ u) ∧ (u ≠ t → σ u ≠ t) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht,
      hs.continuousAt.preimage_mem_nhds (hV.mem_nhds hgV)] with u hu huV
    have huΓ : γ u ∈ Γ := (show γ u ∈ Γ ∩ V from he ▸ mem_image_of_mem γ hu).1
    have hgu : g u ∈ γ '' Ioo l r := by rw [he]; exact ⟨hm huΓ, huV⟩
    obtain ⟨v, hv, hvu⟩ := hgu
    have he' : g u = γ (σ u) := by
      have hsu : σ u = v := (congrArg ρ hvu.symm).trans (hleft hv)
      rw [hsu, hvu]
    refine ⟨he', fun hne heq => hne (hleft.injOn hu ht ?_)⟩
    rw [heq] at he'
    exact F.inj (sub huΓ) (sub hp) (he'.trans eg.symm)
  have htσ : Tendsto σ (𝓝[≠] t) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    have hl := hc.tendsto
    rw [es] at hl
    refine ⟨hl.mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_iff.mpr (hlocal.mono fun _ hu => hu.2)
  have hlim := hs.tendsto_slope.div
    ((hγ t ht).differentiableAt.hasDerivAt.tendsto_slope.comp htσ) (hdγ t ht)
  rw [mul_div_cancel_right₀ _ (hdγ t ht)] at hlim
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
  apply tendsto_const_nhds.congr'
  exact (hlocal.filter_mono nhdsWithin_le_nhds).mono fun _ hu => (real_secants eg hu.1).symm

theorem fixed_in_curve (F : Attracting Ω f p) (hn : Γ.Nonempty)
    (hsub : Γ ⊆ Ω) (hc : IsOpen (Ω \ Γ)) (hm : MapsTo f Γ Γ) : p ∈ Γ := by
  obtain ⟨x, hx⟩ := hn
  by_contra h
  obtain ⟨n, hn'⟩ := ((F.converges (hsub hx)).eventually
    (hc.eventually_mem ⟨F.mem, h⟩)).exists
  exact hn'.2 (hm.iterate n hx)

theorem multiplier_of_curve (D : Domain Ω) (F : Embeds Ω f)
    (C : InvariantCurve Ω T) (hf : f ∈ T) (hp : p ∈ Ω) (hfix : f p = p) :
    (deriv f p).im = 0 := by
  obtain ⟨Γ, hn, hsub, hc, hΓ, hm⟩ := C
  have hpΓ := fixed_in_curve (F.attracting D hp hfix) hn hsub hc (hm _ hf)
  exact tangent F hΓ hsub (hm _ hf) hpΓ hfix

theorem multiplier_of_homothety (D : Domain Ω) (F : Embeds Ω f)
    (C : ConjugateHomothetic Ω T) (hf : f ∈ T) (hp : p ∈ Ω) (hfix : f p = p) :
    (deriv f p).im = 0 := by
  obtain ⟨h, hh, hj, hc⟩ := C
  obtain ⟨c, _, b, he⟩ := hc f hf
  have ha := (hh p hp).differentiableAt.hasDerivAt
  have h1 := ha.comp_of_eq p (F.hol _ hp).differentiableAt.hasDerivAt hfix.symm
  have h2 := ((ha.const_mul (c : ℂ)).add_const b).congr_of_eventuallyEq
    (show h ∘ f =ᶠ[𝓝 p] fun z => (c : ℂ) * h z + b from
      (D.op.eventually_mem hp).mono fun z hz => he z hz)
  have eq := h1.unique h2
  rw [mul_comm] at eq
  rw [mul_right_cancel₀ (no_critical D.op hh hj hp) eq, Complex.ofReal_im]

end RealMultipliers
