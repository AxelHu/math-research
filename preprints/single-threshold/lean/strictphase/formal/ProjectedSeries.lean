import ProjectionDecay
import AffineSeries

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Projection

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] 

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p]

def directions (step : S → I → S) : Chain S I where
  move := step
  p _ i := p.real {i}
  nonneg _ _ := measureReal_nonneg
  total _ := Address.sum_weights p

open Address

/-- The projected random series. The matrix-product input is visible
    as two decaying quantities. -/
theorem singular_coding {ν : Measure F} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (A : I → E →ₗ[ℝ] E) (b : I → E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖)
    (step : S → I → S) (Q : S → E →ₗ[ℝ] F) (unit : ∀ s x, ‖Q s x‖ ≤ ‖x‖)
    (R : S → I → F →ₗ[ℝ] F) (hd : ∀ s i, (R s i).det ≠ 0)
    (comm : ∀ s i x, Q s (A i x) = R s i (Q (step s i) x))
    (g : S → I → ℝ)
    (hg : ∀ s i, g s i = Real.log |(R s i).det| - Real.log (p.real {i}))
    {G a : ℝ} (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (h₁ : (directions p step).Decays ((directions p step).drift g)) (ha : 0 < a)
    (h₂ : (directions p step).Decays (fun s => (directions p step).second g s - a))
    (s₀ : S) :
    ((iid p).map (coded (affine A b))).map (Q s₀) ⟂ₘ ν := by
  obtain ⟨hprob,hi⟩ := series_stationary p b hr hu small
  refine singular_of_decay (directions p step) (fun _ => hp) (affine A b)
    (fun s => Q s) (fun s => (Q s).continuous_of_finiteDimensional.measurable)
    unit R (fun s i => Q s (b i)) hd ?_ (fun _ => hi)
    g hg hG bg h₁ ha h₂ s₀
  intro s i x
  simp only [affine, map_add, comm, directions]

end Projection
end FlagRecovery.Barrier
