import AnalyticOverlaps.FieldFamily

/-!
# From a fast pair to polynomial generation

A capturing subspace is closed under compact limits and actual Lie
brackets, and contains every infinitesimal word ratio. Constants,
inverse derivatives and pullback invariance are not assumed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω J : Set ℂ} {R S a κ : ℝ} {i j : ι} {W : MapSeq} {ℓ : ℕ} {G : Space}

structure Captures (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (G : Space) : Prop where
  contains : ∀ {p q : ℕ → List ι} {U V : MapSeq} {T : ℕ → ℂ} {f : ℂ → ℂ},
    Infinitesimal Ω φ p q U V T f → f ∈ G
  closed : CompactClosed Ω G
  bracket_mem : ∀ {f g : ℂ → ℂ}, f ∈ G → g ∈ G → bracket f g ∈ G

theorem CommonFamily.admissible (h : CommonFamily Ω φ p q W J ℓ) (hG : Captures Ω φ G) :
    Admissible Ω φ G := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf⟩ := h
  have hgen (w : List ι) : inverseDerivative (word φ w) ∈ G := hG.contains (hf w)
  have hid : inverseDerivative (word φ []) = power 0 := by
    funext z
    simp [inverseDerivative, word, power]
  exact ⟨⟨hid ▸ hgen [], hG.bracket_mem⟩, hG.closed, hgen⟩

/-- Either all original maps are real fractional linear in this
coordinate, or every capturing subspace contains every real
polynomial. No generators are postulated for that subspace. -/
theorem ratios_or_projective
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) Ω)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖word φ (q n) z - word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    (∀ i, ProjectiveOn Ω (φ i)) ∨ ∀ H : Space, Captures Ω φ H → AllPolynomials H := by
  have h0 := hroom (mem_closedBall_self hS.le)
  rcases generated_dichotomy ho hc h0 hφ i (abs_pos.mp ha)
    (by simpa using ha') (fun z hz => hlin z hz) with hp | hproj
  · obtain ⟨_, _, _, _, _, h⟩ :=
      generate_family ho hc hR hΩ hS hroom hφ hκ hl hlin ha ha' hj he hne hδ hgap
    exact Or.inr fun _ hG p => generated_le (h.admissible hG) (hp p)
  · exact Or.inl hproj

end AnalyticOverlaps.Field
