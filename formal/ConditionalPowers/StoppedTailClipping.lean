import ConditionalPowers.StoppedAtomicMixture
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.StoppedTailClipping
open StoppedDoubleDeletion
variable {E V : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V]

/-- Analytic inputs quantified over all tail points can be proved on the
actual bounded support. The positive submeasure may be singular or zero;
there is no global boundedness assumption on a linear map on Euclidean space. -/
def clip (R : ℝ) (x : E) := if ‖x‖≤R then x else 0

theorem measurable_clip (R : ℝ) : Measurable (clip (E:=E) R) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_id measurable_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem bounded (R : ℝ) (hR : 0≤R) (x : E) : ‖clip R x‖≤R := by
  unfold clip;split_ifs with h
  · exact h
  · simpa only [norm_zero] using hR

omit [BorelSpace E] in
theorem law (ξ τ : Measure E) (hτ : τ≤ξ) (R : ℝ) (hs : ∀ᵐ x ∂ξ,‖x‖≤R) (F : E→V) :
    τ.map (F ∘ clip R)=τ.map F := by
  apply Measure.map_congr
  filter_upwards [hτ.absolutelyContinuous.ae_le hs] with x hx
  simp only [Function.comp_apply,clip,if_pos hx]

omit [BorelSpace E] in
theorem mixture_law {I : Type*} [Fintype I] (ξ τ : Measure E) (hτ : τ≤ξ)
    (R : ℝ) (hs : ∀ᵐ x ∂ξ,‖x‖≤R) (w : I→ℝ) (F : I→E→V) :
    mixture w τ (fun i=>F i ∘ clip R) = mixture w τ F := by
  unfold mixture
  simp_rw [law ξ τ hτ R hs]

#print axioms mixture_law
end ConditionalPowers.StoppedTailClipping
