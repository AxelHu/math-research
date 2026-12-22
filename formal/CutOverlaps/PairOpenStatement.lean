import CutOverlaps.PairOpenReal

/-! Real-multiplier classification from the hypotheses on the
original plane domain, with relative compactness of letter images.
No boundedness or simple connectedness of the domain is required. -/

noncomputable section
open Set
namespace RealMultipliers.OpenFamily

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

theorem of_data (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (φ i) Ω) (inj : ∀ i, InjOn (φ i) Ω)
    (compact : ∀ i, IsCompact (closure (φ i '' Ω))) (sub : ∀ i, closure (φ i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, φ i p = p) : OpenFamily Ω φ := by
  refine ⟨op,conn,fun i => ⟨fun _ hz => sub i (subset_closure (mem_image_of_mem _ hz)),
    inj i,(hol i).analyticOnNhd op,sub i⟩,compact,?_⟩
  intro p hp
  exact not_forall.mp fun fixed => moves ⟨p,hp,fixed⟩

theorem real_multipliers [Finite ι] (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (φ i) Ω) (inj : ∀ i, InjOn (φ i) Ω)
    (compact : ∀ i, IsCompact (closure (φ i '' Ω))) (sub : ∀ i, closure (φ i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, φ i p = p) :
    (∀ w : List ι, w ≠ [] → (∃! p, p ∈ Ω ∧ word φ w p = p) ∧
      ∀ p ∈ Ω, word φ w p = p → 0 < ‖deriv (word φ w) p‖ ∧ ‖deriv (word φ w) p‖ < 1) ∧
    ((∀ w : List ι, w ≠ [] → ∀ p ∈ Ω, word φ w p = p → (deriv (word φ w) p).im = 0) ↔
      InvariantCurve Ω (range φ) ∨ ConjugateHomothetic Ω (range φ)) ∧
    (AllReal Ω φ → ¬ConjugateHomothetic Ω (range φ) →
      ∀ w : List ι, w ≠ [] → ∀ p ∈ Ω, word φ w p = p →
        ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Ω ∧ InjOn H Ω ∧ Bornology.IsBounded (H '' Ω) ∧
          H p = 0 ∧ deriv H p = 1 ∧ (∀ z ∈ Ω, H (word φ w z) = deriv (word φ w) p * H z) ∧
          FiniteLineCurve Ω (range φ) H) := by
  have F := of_data op conn hol inj compact sub moves
  exact ⟨F.fixed_point,F.real_iff,fun R nh w hw _ hp hf => F.linearized_curve R nh w hw hp hf⟩

end RealMultipliers.OpenFamily
