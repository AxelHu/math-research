import SingularTransport
import LetterWalk

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory
open scoped ENNReal

namespace Row

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {p : I → ℝ} {μ ν : Measure X}

def system (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (f : I → X → X) (hcont : ∀ i, Continuous (f i))
    (hs : ∀ E, MeasurableSet E → μ.real E = ∑ i, p i * μ.real (f i ⁻¹' E))
    (vol : ∀ i K, IsCompact K → ν.real (f i '' K) ≤ p i * Real.exp (δ i) * ν.real K) :
    Images (chain hp h1 δ) id (fun _ => μ) ν where
  act := fun _ => f
  cont := fun _ => hcont
  push := fun _ => hs
  expand := by
    intro s i K hK
    simpa only [chain, id, add_sub_cancel_left] using vol i K hK

theorem tight [T2Space X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (ε : ℝ) (he : 0 < ε) :
    ∃ K, IsCompact K ∧ μ.real Kᶜ ≤ ε := by
  have h₁ := measure_ne_top μ Set.univ
  have h₂ := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨K,_,hK,h⟩ := MeasurableSet.univ.exists_isCompact_diff_lt h₁ h₂
  rw [show (Set.univ \ K) = Kᶜ from Set.ext (fun _ =>
    ⟨fun hx => hx.2, fun hx => ⟨Set.mem_univ _, hx⟩⟩)] at h
  refine ⟨K, hK, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le).trans_eq
    (ENNReal.toReal_ofReal he.le)

/-- An invariant probability with nondegenerate centred log-volume bounds
    is singular, even in the presence of exact overlaps. -/
theorem singular [T2Space X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] [IsFiniteMeasureOnCompacts ν]
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (hc : ∑ i, p i * δ i = 0) (hn : ∃ i, δ i ≠ 0)
    (f : I → X → X) (hcont : ∀ i, Continuous (f i))
    (hs : ∀ E, MeasurableSet E → μ.real E = ∑ i, p i * μ.real (f i ⁻¹' E))
    (vol : ∀ i K, IsCompact K → ν.real (f i '' K) ≤ p i * Real.exp (δ i) * ν.real K) :
    μ ⟂ₘ ν := by
  apply (system hp h1 f hcont hs vol).singular (walk hp h1 hc)
    (variance hp h1 δ) (spread_pos hp hn)
  · intro ε he
    obtain ⟨K,hK,htail⟩ := tight (μ := μ) ε he
    exact ⟨K,hK,fun _ => htail⟩
  · exact fun L => ⟨L+1,rfl,show L < L+1 by linarith⟩

end Row
end FlagRecovery.Barrier
