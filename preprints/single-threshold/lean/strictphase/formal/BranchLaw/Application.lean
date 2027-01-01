import BranchLaw.Line

/-! # The common profile under the critical matrix assumptions -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Main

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

/-- The frame is fixed before the exceptional set of translations.
For that frame one event suffices for every finite word length. -/
theorem critical (X₀ : Frame I r) :
    (∀ X : Frame I r, ∀ b, (iid p).map (position A b X) ⟂ₘ ν) ∧
    ∃ G, Profiles p A ρ μ ν G ∧ ∀ X : Frame I r,
      Measurable (fun z : (L → Space I) × Space (Fin r) ↦ field G z.1 X z.2) ∧
      ∀ᵐ b ∂μ, 0 < ν (site G b X) ∧
        Returns ν ((iid p).map (position A b X)) (field G b X) ∧
        (∀ᵐ x ∂ν, ∀ n : ℕ, field G b X x =
          ∑ w : Word L n, term p A b (field G b) X w x) ∧
        (Enclosed ν A b X G →
          ∀ᵐ x ∂ν, x ∈ range (position A b X) ↔ 0 < field G b X x) := by
  obtain ⟨G,H⟩ := build hρ hA μ ν hp hh hc X₀
  refine ⟨original hρ hA ν hp hh hc,G,H,fun X ↦ ⟨H.meas X,?_⟩⟩
  filter_upwards [H.positive X,H.words X,H.cylinders hp X] with b hb he hh'
  exact ⟨hb.1,hb.2,he,hh'⟩

omit hc in
theorem line (X : Frame I 1) (he : Fintype.card I = 1) (hc₁ : CriticalModel p A 1)
    [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))]
    (vol : Measure (Space (Fin 1))) [vol.IsAddHaarMeasure] :
    ∃ G, Profiles p A ρ μ vol G ∧
      ∀ᵐ b ∂μ, Returns vol ((iid p).map (position A b X)) (field G b X) ∧
        ∀ᵐ x ∂vol, x ∈ range (position A b X) ↔ 0 < field G b X x := by
  obtain ⟨G,H⟩ := build hρ hA μ vol hp hh hc₁ X
  refine ⟨G,H,?_⟩
  filter_upwards [H.positive X,H.line hρ hA hp hh X he] with b hb ht
  exact ⟨hb.2,ht⟩

end Main

end BranchLaw
end
