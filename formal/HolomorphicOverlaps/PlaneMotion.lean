import HolomorphicOverlaps.PlaneTransport

/-!
# Appending a common inner word to a genuine comparison pair

The resulting velocities are certified by actual equal-length
positive words, with exact inverse actions on every compact test set.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology Function

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}
  {p q : ℕ → List ι} {U V : MapSeq} {T : ℕ → ℂ} {W : ℂ → ℂ}

theorem append_inner (h : Infinitesimal Ω φ p q U V T W) (ho : IsOpen Ω)
    (w : List ι) (hf : Regular Ω (word φ w)) (hi : InjOn (word φ w) Ω) :
    Infinitesimal Ω φ (fun j => w ++ p j) (fun j => w ++ q j)
      (conjugated Ω (word φ w) U) (conjugated Ω (word φ w) V) T (pullback (word φ w) W) := by
  let F := word φ w
  have hu {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ Ω) :=
    hf.transport_exact ho hi h.motion.forward hc hk
  have hv {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ Ω) :=
    hf.transport_exact ho hi h.motion.backward hc hk
  refine ⟨⟨fun j => by simp [h.words.length j], ?_⟩, h.small, h.signed, ?_,
    (hf.transport ho hi h.motion.forward).first, (hf.transport ho hi h.motion.backward).first⟩
  · intro K hc hk
    have hfk := hc.image_of_continuousOn (hf.analytic.continuousOn.mono hk)
    have hsub : F '' K ⊆ Ω := image_subset_iff.mpr fun _ hz => hf.maps (hk hz)
    filter_upwards [h.words.equations _ hfk hsub, hu hc hk, hv hc hk] with j he h₁ h₂
    refine ⟨h₁.2.1, h₂.2.1, ?_, ?_⟩
    · intro z hz
      rw [word_append, word_append, comp_apply, comp_apply, h₁.2.2 z hz]
      exact he.2.2.1 _ (mem_image_of_mem _ hz)
    intro z hz
    rw [word_append, word_append, comp_apply, comp_apply, h₂.2.2 z hz]
    exact he.2.2.2 _ (mem_image_of_mem _ hz)
  intro K hc hk
  have hfk := hc.image_of_continuousOn (hf.analytic.continuousOn.mono hk)
  have hsub : F '' K ⊆ Ω := image_subset_iff.mpr fun _ hz => hf.maps (hk hz)
  filter_upwards [h.analytic _ hfk hsub, hu hc hk, hv hc hk] with j he h₁ h₂
  refine ⟨h₁.1, h₂.1, ?_, ?_⟩
  · intro z hz
    change invFunOn F Ω (V j (F (conjugated Ω F U j z))) = z
    unfold F
    rw [h₁.2.2 z hz, he.2.2.1 (mem_image_of_mem _ hz)]
    exact hi.leftInvOn_invFunOn (hk hz)
  intro z hz
  change invFunOn F Ω (U j (F (conjugated Ω F V j z))) = z
  unfold F
  rw [h₂.2.2 z hz, he.2.2.2 (mem_image_of_mem _ hz)]
  exact hi.leftInvOn_invFunOn (hk hz)

lemma word_injective (hr : ∀ i, Regular Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω)
    (w : List ι) : InjOn (word φ w) Ω := by
  induction w with
  | nil => exact injOn_id Ω
  | cons i w ih => exact ih.comp (hi i) (hr i).maps

variable {f : List ι} {μ u : ℂ}

theorem Chart.from_translation (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω)
    (hu : u ≠ 0) (hm : Infinitesimal Ω φ p q U V T (fun _ => u)) (a b c : ℂ) :
    Available Ω φ (quadratic a b c) :=
  h.available hu (fun w =>
    ((append_inner hm h.domain w (h.regular w) (word_injective h.letters hi w)).traced
      h.domain).available) a b c

theorem Chart.track_quadratic (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω)
    (hu : u ≠ 0) (hm : Infinitesimal Ω φ p q U V T (fun _ => u)) (a b c : ℂ)
    {J K : Set ℂ} {T₀ ε : ℝ} {X : ℝ → ℂ → ℂ} (hk : IsCompact K) (hs : K ⊆ Ω)
    (hp : Paths (quadratic a b c) J K T₀ X) (he : 0 < ε) :
    Follows Ω φ J K T₀ X ε :=
  (h.from_translation hi hu hm a b c).follow h.domain hk hs hp he

end HolomorphicOverlaps
