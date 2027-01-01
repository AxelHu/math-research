import MomentCorrections
import ProjectedSingular

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Projection

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] {μ : Measure E} [IsProbabilityMeasure μ]

variable {I : Type*} [Fintype I] {ν : Measure F} [ν.IsAddHaarMeasure]

/-- It suffices to have summable errors for two scalar observables.
    The Poisson series supply both corrections in the singularity argument. -/
theorem singular_of_decay (P : Chain S I) (hp : ∀ s i, 0 < P.p s i)
    (f : I → E → E) (Q : S → E → F)
    (hQ : ∀ s, Measurable (Q s)) (unit : ∀ s x, ‖Q s x‖ ≤ ‖x‖)
    (A : S → I → F →ₗ[ℝ] F) (b : S → I → F)
    (hd : ∀ s i, (A s i).det ≠ 0)
    (comm : ∀ s i x, Q s (f i x) = A s i (Q (P.move s i) x) + b s i)
    (inv : ∀ s L, MeasurableSet L → μ.real L = ∑ i, P.p s i * μ.real (f i ⁻¹' L))
    (g : S → I → ℝ)
    (hg : ∀ s i, g s i = Real.log |(A s i).det| - Real.log (P.p s i))
    {G a : ℝ} (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (h₁ : P.Decays (P.drift g)) (ha : 0 < a)
    (h₂ : P.Decays (fun s => P.second g s - a)) (s₀ : S) :
    μ.map (Q s₀) ⟂ₘ ν := by
  obtain ⟨D,hD,hψ⟩ := h₁.bound
  obtain ⟨q,L,bq,qeq⟩ := P.second_clock g ha h₂
  have jump := P.corrected_bound g bg hψ
  exact singular P hp f Q hQ unit A b hd comm inv (P.poisson (P.drift g)) q hD
    (show 0 ≤ G + D + D by positivity) hψ bq g hg (P.mean_zero g h₁) jump ha qeq s₀

end Projection
end FlagRecovery.Barrier
