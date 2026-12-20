import HolomorphicOverlaps.PlaneMultiplier

/-!
# A nonreal original multiplier and superexponential distinct pairs

Only the chosen fixed point is supplied. Neither a derivative upper
bound nor a linearizing coordinate nor a distortion estimate is input.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω Δ V K : Set ℂ} {φ : ι → ℂ → ℂ}
  {f : List ι} {o : ℂ} {C : ℝ} {p q : ℕ → List ι} {u : ℕ → ℝ}

structure NonrealSystem (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (f : List ι) (o : ℂ) : Prop where
  center : o ∈ Ω
  fixed : word φ f o = o
  nonreal : (deriv (word φ f) o).im ≠ 0
  separate : ¬ ∃ x ∈ Ω, ∀ i, φ i x = x
  nonlinear : ¬ AffineIn Ω φ

lemma NonrealSystem.nonempty (g : NonrealSystem Ω φ f o) : f ≠ [] := by
  intro he
  have hn := g.nonreal
  simp [he, word] at hn

theorem Neighborhood.normalized (h : Neighborhood Ω Δ φ) (g : NonrealSystem Ω φ f o) :
    ‖deriv (word φ f) o‖ < 1 ∧
      ∃ H, Linearizer Δ (word φ f) H o (deriv (word φ f) o) ∧ deriv H o = 1 := by
  have hr := Regular.words h.letters f
  have hm := (h.returns g.nonempty).mono_right subset_closure
  have hs := fixed_deriv_lt_one h.outer hr.analytic h.compact h.contains hm
    (h.sub g.center) g.fixed
  exact ⟨hs, hr.linearize h.outer h.connected h.compact h.contains hm
    (h.sub g.center) g.fixed rfl hs (word_injective h.letters h.injective f)⟩

def OriginalDisks (κ : Type*) (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (f : List ι) (o : ℂ) : Prop :=
  ∃ Δ H, Neighborhood Ω Δ φ ∧ Linearizer Δ (word φ f) H o (deriv (word φ f) o) ∧
    deriv H o = 1 ∧ Compares κ Ω Δ φ H

variable (κ : Type*) [Finite κ] [Finite ι]

theorem DomainSystem.original (h : DomainSystem Ω V φ) (g : NonrealSystem Ω φ f o)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (hf : FastOn φ p q K C u) : OriginalDisks κ Ω φ f o := by
  obtain ⟨Δ, hΔ, _⟩ := h.extend g.center h.ambient h.wider
  obtain ⟨hs, H, hl, hd⟩ := hΔ.normalized g
  have hz : ∃ i, φ i o ≠ o := not_forall.mp (fun he => g.separate ⟨o, g.center, he⟩)
  exact ⟨Δ, H, hΔ, hl, hd, hl.compares κ hΔ g.nonempty g.nonreal hs hz
    g.nonlinear hK hne hk hv hf⟩

theorem DomainSystem.from_gap (h : DomainSystem Ω V φ) (g : NonrealSystem Ω φ f o)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop) : OriginalDisks κ Ω φ f o :=
  h.original κ g hK hne hk hv (fast_positive_gap hK.isBounded hne hv heq hlog)

theorem DomainSystem.from_failure (h : DomainSystem Ω V φ) (g : NonrealSystem Ω φ f o)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (hf : ¬ ExponentialLower φ K) : OriginalDisks κ Ω φ f o := by
  obtain ⟨p, q, hfast⟩ := fast_of_no_lower hK.isBounded hv hf
  exact h.original κ g hK hne hk hv hfast

end HolomorphicOverlaps
