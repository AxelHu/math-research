import Recovery.Weak

/-! # Recovering the singular projected law from the same density -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Critical

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)

include hρ hA hp hh hc

set_option maxHeartbeats 750000 in
theorem critical (X : Frame I r) :
    (∀ b : L → Space I, (iid p).map (position A b X) ⟂ₘ ν) ∧
    ∃ F : (L → Space I) → Space (Fin r) → ℝ,
      Measurable (fun z : (L → Space I) × Space (Fin r) ↦ F z.1 z.2) ∧
      (∀ b x, x ∉ range (position A b X) → F b x = 0) ∧
      ∀ᵐ b ∂μ, 0 < ν (range (position A b X)) ∧
        Returns ν ((iid p).map (position A b X)) (F b) := by
  obtain ⟨h,G,hm,hs,hg⟩ := Slices.critical hρ hA μ ν hp hh hc X
  refine ⟨h,fun b ↦ profile (G b),hm.ennreal_toReal,?_,?_⟩
  · intro b x hx
    change (totalDensity (G b) x).toReal = 0
    rw [hs b x hx,ENNReal.toReal_zero]
  filter_upwards [hg] with b hb
  exact ⟨hb.2.2.2,recovery hb.1⟩

end Critical

end Recovery
end
