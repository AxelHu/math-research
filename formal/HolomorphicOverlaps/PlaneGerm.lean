import HolomorphicOverlaps.PlaneProportional

/-!
# Every nonconstant continued linearizing germ works

Even if injectivity is only known on the physical domain, continuation
of a nonconstant germ is automatically a coordinate on the return domain.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω Δ V U K : Set ℂ} {φ : ι → ℂ → ℂ}
  {H : ℂ → ℂ} {f : List ι} {o : ℂ} {p q : ℕ → List ι}

theorem Neighborhood.germ (h : Neighborhood Ω Δ φ) (g : NonrealSystem Ω φ f o)
    (ha : AnalyticOnNhd ℂ H Δ) (hn : ∃ x ∈ Ω, H x ≠ H o)
    (he : H ∘ word φ f =ᶠ[𝓝 o] fun z => deriv (word φ f) o * H z) :
    Linearizer Δ (word φ f) H o (deriv (word φ f) o) := by
  obtain ⟨_, G, hg, h₁⟩ := h.normalized g
  have hr := Regular.words h.letters f
  have hev : EqOn (H ∘ word φ f) (fun z => deriv (word φ f) o * H z) Δ :=
    (ha.comp hr.analytic hr.maps).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul ha) h.connected hg.center he
  have hμ : deriv (word φ f) o ≠ 0 := fun h' => g.nonreal (by rw [h']; rfl)
  have hz : H o = 0 := by
    have heo := he.eq_of_nhds
    rw [comp_apply, g.fixed] at heo
    by_contra h₀
    have hunit : deriv (word φ f) o = 1 :=
      mul_right_cancel₀ h₀ (heo.symm.trans (one_mul _).symm)
    exact g.nonreal (by rw [hunit]; rfl)
  have hprop : EqOn H (fun z => deriv H o * G z) Δ := by
    intro x hx
    exact hg.proportional h₁ hr.maps hμ ha hz (fun _ hy => hev hy) hx
      (hr.approaches h.outer h.connected h.compact h.contains
        ((h.returns g.nonempty).mono_right subset_closure) hg.center g.fixed hx)
  have hd : deriv H o ≠ 0 := by
    obtain ⟨x, hx, hx'⟩ := hn
    intro hzero
    exact hx' ((hprop (h.sub hx)).trans (by simp only [hzero, zero_mul, hz]))
  refine ⟨⟨h.outer, ha, ?_, ?_⟩, hg.center, hz, fun _ hx => hev hx⟩
  · intro z hz'
    have hu : H =ᶠ[𝓝 z] fun x => deriv H o * G x :=
      mem_of_superset (h.outer.mem_nhds hz') (fun _ hx => hprop hx)
    rw [hu.deriv_eq, ((hg.analytic z hz').differentiableAt.hasDerivAt.const_mul _).deriv]
    exact mul_ne_zero hd (hg.regular _ hz')
  · intro x hx y hy hxy
    exact hg.injective hx hy (mul_left_cancel₀ hd
      ((hprop hx).symm.trans (hxy.trans (hprop hy))))

end HolomorphicOverlaps
