import AffineSingular
import ProjectiveLift

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Projection

section

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] {μ : Measure E}

theorem tight [IsProbabilityMeasure μ] (Q : S → E → F) (hQ : ∀ s, Measurable (Q s))
    (unit : ∀ s x, ‖Q s x‖ ≤ ‖x‖) (ε : ℝ) (he : 0 < ε) :
    ∃ K : Set F, IsCompact K ∧ ∀ s, (μ.map (Q s)).real Kᶜ ≤ ε := by
  obtain ⟨K,hK,ht⟩ := Row.tight (μ := μ) ε he
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun s => ?_⟩
  rw [Measure.real, Measure.map_apply (hQ s) (isCompact_closedBall (0 : F) r).measurableSet.compl]
  refine le_trans (measureReal_mono ?_) ht
  intro x hx h
  have hx' := hr h
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  exact hx (Metric.mem_closedBall.mpr
    (by rw [dist_zero_right]; exact (unit s x).trans hx'))

end

variable {E F S I : Type*} [Fintype I] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E}

theorem push (P : Chain S I) (f : I → E → E) (Q : S → E → F)
    (hQ : ∀ s, Measurable (Q s)) (g : S → I → F → F)
    (hg : ∀ s i, Measurable (g s i))
    (comm : ∀ s i x, Q s (f i x) = g s i (Q (P.move s i) x))
    (inv : ∀ s L, MeasurableSet L →
      μ.real L = ∑ i, P.p s i * μ.real (f i ⁻¹' L))
    (s : S) (L : Set F) (hL : MeasurableSet L) :
    (μ.map (Q s)).real L =
      ∑ i, P.p s i * (μ.map (Q (P.move s i))).real (g s i ⁻¹' L) := by
  change ((μ.map (Q s)) L).toReal = _
  rw [Measure.map_apply (hQ s) hL]
  change μ.real (Q s ⁻¹' L) = _
  rw [inv s _ (hQ s hL)]
  apply sum_congr rfl
  intro i _
  have he : f i ⁻¹' (Q s ⁻¹' L) = Q (P.move s i) ⁻¹' (g s i ⁻¹' L) := by
    ext x
    simp only [Set.mem_preimage, comm]
  rw [he, Measure.real, Measure.real, Measure.map_apply (hQ _) (hg _ _ hL)]

end Projection
end FlagRecovery.Barrier
