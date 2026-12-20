import HolomorphicOverlaps.PlaneCompress

/-!
# Quadratic motions before choosing an ambient domain

A free motion has a compact trajectory set at each of finitely many
stages. Its endpoints need not be contained in one common ball until
the final compression is chosen.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

inductive FreeMotion : Set ℂ → (ℂ → ℂ) → Prop
  | identity {J : Set ℂ} (hc : IsCompact J) : FreeMotion J id
  | path {a b c : ℂ} {T : ℝ} {J K : Set ℂ} {X : ℝ → ℂ → ℂ} (hc : IsCompact K)
      (hp : Paths (quadratic a b c) J K T X) : FreeMotion J (X T)
  | congr {J : Set ℂ} {F H : ℂ → ℂ} (hf : FreeMotion J F) (he : EqOn F H J) :
      FreeMotion J H
  | comp {J K : Set ℂ} {F H : ℂ → ℂ} (hh : FreeMotion K H) (hf : FreeMotion J F)
      (hc : IsCompact K) (hm : MapsTo F J K) : FreeMotion J (H ∘ F)

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ} {p : ℂ} {F H : ℂ → ℂ}

theorem FreeMotion.compress (h : FreeMotion J F) (ctx : Stage Ω φ D L) (hp : p ∈ D) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Reach Ω φ D L (zoom p a '' J) (zoom p a ∘ F ∘ zoom p a⁻¹) := by
  induction h with
  | @identity J hc =>
    filter_upwards [zoom_small ctx.inner hp hc, self_mem_nhdsWithin] with a hs ha
    apply (Reach.identity hs).congr
    intro z _
    exact (zoom_right p ha z).symm
  | path hc hpath =>
    filter_upwards [zoom_small ctx.inner hp hc, self_mem_nhdsWithin] with a hs ha
    obtain ⟨a', b', c', hh⟩ := zoom_paths hpath p ha
    exact ctx.flow (hc.image (zoom_continuous p a)) hs hh
  | congr _ he ih =>
    filter_upwards [ih, self_mem_nhdsWithin] with a ha ha'
    apply ha.congr
    rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, zoom_left p ha', he hx]
  | @comp J K F H _ _ hc hm hh hf =>
    filter_upwards [hh, hf, self_mem_nhdsWithin] with a hh' hf' ha
    have hm' : MapsTo (zoom p a ∘ F ∘ zoom p a⁻¹) (zoom p a '' J) (zoom p a '' K) := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [Function.comp_apply, zoom_left p ha]
      exact mem_image_of_mem _ (hm hx)
    apply (hh'.comp hf' ctx (hc.image (zoom_continuous p a)) hm').congr
    intro z _
    simp only [Function.comp_apply, zoom_left p ha]

lemma FreeMotion.single {a b c : ℂ} {X : ℝ → ℂ → ℂ} {T : ℝ} (hc : IsCompact J)
    (ht : 0 < T) (hi : ∀ x ∈ J, X 0 x = x)
    (hu : ContinuousOn (fun p : ℝ × ℂ => X p.1 p.2) (Icc 0 T ×ˢ J))
    (he : ∀ x ∈ J, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => X s x) (quadratic a b c (X t x)) t) : FreeMotion J (X T) := by
  apply FreeMotion.path ((isCompact_Icc.prod hc).image_of_continuousOn hu)
  exact ⟨ht, hi, fun x hx t ht' => ⟨(t,x), ⟨ht', hx⟩, rfl⟩,
    fun x hx t ht' => (he x hx t ht').hasDerivWithinAt⟩

end HolomorphicOverlaps
