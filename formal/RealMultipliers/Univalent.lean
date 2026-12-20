import RealMultipliers.Koenigs
import Mathlib.Analysis.Complex.OpenMapping

/-! A holomorphic injection has no critical points. The inverse is continuous by
the open mapping theorem and analytic across any putative critical value by removability. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers
variable {Ω : Set ℂ} {f : ℂ → ℂ} {p : ℂ}

theorem no_critical (ho : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω) (hj : InjOn f Ω)
    (hp : p ∈ Ω) : deriv f p ≠ 0 := by
  have nonconst : ¬ (∀ᶠ z in 𝓝 p, f z = f p) := by
    intro h
    have hh : ∀ᶠ z in 𝓝[≠] p, z = p :=
      ((h.and (ho.eventually_mem hp)).filter_mono nhdsWithin_le_nhds).mono fun _ hz =>
        hj hz.2 hp hz.1
    exact (hh.and (show ∀ᶠ z in 𝓝[≠] p, z ≠ p from self_mem_nhdsWithin)).exists.elim
      fun _ h' => h'.2 h'.1
  have hne : ∀ᶠ z in 𝓝[≠] p, deriv f z ≠ 0 := by
    apply (hf p hp).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hzero
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp (hzero.and (ho.eventually_mem hp))
    apply nonconst
    have hsub : ball p r ⊆ Ω := fun _ hz => (hs hz).2
    filter_upwards [ball_mem_nhds p hr] with z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p r).isPreconnected
      (hf.differentiableOn.mono hsub) (fun _ ht => (hs ht).1) hz (mem_ball_self hr)
  let k := invFunOn f Ω
  have hl : ∀ᶠ z in 𝓝 p, k (f z) = z :=
    (ho.eventually_mem hp).mono fun _ hz => hj.leftInvOn_invFunOn hz
  have hl' : k ∘ f =ᶠ[𝓝 p] id := hl
  have hm : 𝓝 (f p) ≤ map f (𝓝 p) :=
    (hf p hp).eventually_constant_or_nhds_le_map_nhds.resolve_left nonconst
  have hc : ContinuousAt k (f p) := by
    rw [ContinuousAt, hl.self_of_nhds]
    apply Filter.Tendsto.mono_left _ hm
    exact tendsto_map'_iff.mpr (tendsto_id.congr' hl'.symm)
  have hd : ∀ᶠ y in 𝓝[≠] f p, DifferentiableAt ℂ k y := by
    rw [eventually_nhdsWithin_iff]
    apply Filter.Eventually.filter_mono hm
    rw [eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.mp hne, ho.eventually_mem hp] with z hz hzΩ hneq
    have hcrit := hz (fun e => hneq (congrArg f e))
    have hinv := (hf z hzΩ).hasStrictDerivAt.to_local_left_inverse hcrit
      (show ∀ᶠ x in 𝓝 z, k (f x) = x from
        (ho.eventually_mem hzΩ).mono fun _ hx => hj.leftInvOn_invFunOn hx)
    exact hinv.hasDerivAt.differentiableAt
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc
  have hc' := ha.differentiableAt.hasDerivAt.comp p (hf p hp).differentiableAt.hasDerivAt
  have he := (hc'.congr_of_eventuallyEq
    (show id =ᶠ[𝓝 p] k ∘ f from hl'.symm)).unique (hasDerivAt_id p)
  intro h
  rw [h, mul_zero] at he
  exact zero_ne_one he

/-- A holomorphic self-embedding with relatively compact image. -/
structure Embeds (Ω : Set ℂ) (f : ℂ → ℂ) : Prop where
  maps : MapsTo f Ω Ω
  inj : InjOn f Ω
  hol : AnalyticOnNhd ℂ f Ω
  inner : closure (f '' Ω) ⊆ Ω

theorem Embeds.comp {g : ℂ → ℂ} (F : Embeds Ω f) (G : Embeds Ω g) :
    Embeds Ω (f ∘ g) := by
  refine ⟨F.maps.comp G.maps, F.inj.comp G.inj G.maps, F.hol.comp G.hol G.maps, ?_⟩
  exact (closure_mono (show (f ∘ g) '' Ω ⊆ f '' Ω from by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨g z, G.maps hz, rfl⟩)).trans F.inner

structure Domain (Ω : Set ℂ) : Prop where
  op : IsOpen Ω
  conn : IsConnected Ω
  bounded : Bornology.IsBounded Ω

end RealMultipliers
