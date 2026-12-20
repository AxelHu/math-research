import AnalyticOverlaps.FieldPropagate

/-!
# Polynomial flows from fast pairs observed on a line segment

The hypotheses are in a common linearizing coordinate. The observation
segment starts at the fixed point. The result also applies when that
point is an endpoint of the real observation interval.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {b : ℂ} {Ω : Set ℂ} {κ a : ℝ} {i : ι}

theorem FastSegment.alternative (h : FastSegment φ p q b) (hb : b ≠ 0)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hbd : Bornology.IsBounded Ω)
    (h₀ : (0 : ℂ) ∈ Ω) (hφ : ∀ i, Branch Ω (φ i))
    (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j 0 = 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) Ω) :
    (∀ j, ProjectiveOn Ω (φ j)) ∨ (AllTraces Ω φ ∧ PolynomialFlows Ω φ) := by
  obtain ⟨R, hR, hΩ⟩ := hbd.subset_closedBall_lt 0 (0 : ℂ)
  obtain ⟨j, hj⟩ := not_forall.mp hm
  obtain ⟨S, δ, hS, hroom, hδ, hgap⟩ := h.propagate hb ho h₀ hR hΩ hφ hκ
  exact (polynomial_traces_or_projective ho hc hR hΩ hS hroom hφ hκ hl hlin ha ha' hj
    he hne hδ hgap).imp_right fun ht => ⟨ht, ht.flows ho⟩

end AnalyticOverlaps.Field
