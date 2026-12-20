import AnalyticOverlaps.FieldObserved

/-!
# A real observation criterion for polynomial flows

This formulation starts with the logarithmic superexponential rate
and with distinct word maps on the observed set. The set only needs
to contain a nontrivial segment starting at the fixed point.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} [Finite ι] {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {e : ℕ → ℝ} {b : ℂ} {Ω J : Set ℂ} {κ a D : ℝ} {i : ι}

theorem FastOn.alternative (h : FastOn φ p q J D e) (hb : b ≠ 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, b * (t : ℂ) ∈ J) (hJ : J ⊆ Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hbd : Bornology.IsBounded Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j 0 = 0) :
    (∀ j, ProjectiveOn Ω (φ j)) ∨ (AllTraces Ω φ ∧ PolynomialFlows Ω φ) := by
  have h₀ : (0 : ℂ) ∈ Ω := hJ (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)
  exact (h.segment hseg).alternative hb ho hc hbd h₀ hφ hκ hl hlin ha ha' hm h.length
    (h.distinct.mono fun _ hj heq => hj (heq.mono hJ))

/-- A nondegenerate interval in the linearizing coordinate is enough,
even if zero is one endpoint. -/
theorem FastOn.convex_alternative (h : FastOn φ p q J D e)
    (hconv : Convex ℝ J) (hzero : (0 : ℂ) ∈ J) (hne : ∃ b ∈ J, b ≠ (0 : ℂ)) (hJ : J ⊆ Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hbd : Bornology.IsBounded Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j 0 = 0) :
    (∀ j, ProjectiveOn Ω (φ j)) ∨ (AllTraces Ω φ ∧ PolynomialFlows Ω φ) := by
  obtain ⟨b, hb, hb'⟩ := hne
  refine h.alternative hb' ?_ hJ ho hc hbd hφ hκ hl hlin ha ha' hm
  intro t ht
  have hi := hconv hb hzero ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  simpa [Complex.real_smul, mul_comm] using hi

end AnalyticOverlaps.Field
