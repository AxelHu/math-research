import AnalyticOverlaps.FieldAdd

/-!
# Actual infinitesimal traces for all real polynomial fields

The conclusion involves only finite lists of equal-length positive
word comparisons and their uniform tests. There is no assumption
of Lie closure, compatibility of step sizes or flow realization.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω : Set ℂ} {R S a κ : ℝ} {i j : ι}

def AllTraces (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ P : Polynomial ℝ, Available Ω φ (fun z => P.eval₂ (algebraMap ℝ ℂ) z)

/-- A first-order form of the polynomial generation statement with
full intermediate traces. -/
theorem polynomial_traces_or_projective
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
    (∀ i, ProjectiveOn Ω (φ i)) ∨ AllTraces Ω φ := by
  rcases ratios_or_projective ho hc hR hΩ hS hroom hφ hκ hl hlin ha ha' hj he hne hδ hgap
    with hh | ht
  · exact Or.inl hh
  · exact Or.inr (ht _ (captures_attainable ho))

theorem AllTraces.sequence (h : AllTraces Ω φ) (ho : IsOpen Ω) (P : Polynomial ℝ) :
    ∃ A B T, TracedMotion Ω φ A B T (fun z => P.eval₂ (algebraMap ℝ ℂ) z) :=
  (h P).traced ho

/-- A directly usable finite-time test. At each sufficiently small
positive time both maps have traces with all intermediate points
within ε, while the endpoint displacement error is bounded by εt. -/
theorem AllTraces.small_times (h : AllTraces Ω φ) (ho : IsOpen Ω) (P : Polynomial ℝ)
    {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ t : ℝ, 0 < t → t ≤ u →
      ∃ A B, Trial Ω φ K ε t (fun z => P.eval₂ (algebraMap ℝ ℂ) z) A B :=
  (h P).synchronize ho hc hk he

end AnalyticOverlaps.Field
