import ConditionalPowers.TrueLabelRows
import ConditionalPowers.TrueBlockGeometry
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Metric Real
open scoped Classical
namespace ConditionalPowers.FreshGridEntropy
open BlockGridGeometry EntropyLower EntropyObservations MeasureLabelEntropy EntropyFromLabels
variable {X S J : Type*} [MeasurableSpace X] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype J] [DecidableEq J]

/-- A bounded error in *label units* costs only a fixed additive entropy
constant. The RHS is the predictable mean of the true child row, not
a fresh entropy wrongly assigned to a conditioned prefix. -/
theorem gain (μ : Measure X) [IsProbabilityMeasure μ] (w : X→S) (hw : Measurable w)
    (good : S→Prop) (p : Subtype good→ℝ) (hp : ∀ i,p i=μ.real (w ⁻¹' {i.val})) (ht : ∑ i,p i=1)
    (y : S→J→ℝ) (v : X→J→ℝ) (hv : Measurable v) (L K C : ℕ)
    (hy : ∀ x j,|(y (w x)) j|≤(L:ℝ)) (hd : ∀ x,‖v x-y (w x)‖+1≤(C:ℝ)) :
    let g := fun s=>observe L (y s)
    entropy μ ((observe K) ∘ v) - (Fintype.card J:ℝ)*log (2*C+1) ≤
      ∑ i,p i*(-log (labelMass p (fun i=>g i.val) (g i.val))) := by
  classical
  intro g
  rw [TrueLabelRows.mean_eq μ w hw good p hp ht g]
  let B : ℝ := (2*C+1)^Fintype.card J
  have hB : 0<B := by dsimp [B];positivity
  have H := actual_observation_entropy μ (g ∘ w) (observe K ∘ v) ((measurable_of_finite g).comp hw)
    ((observe_measurable K).comp hv) (fun a=>window K (corner a) C) hB
    (fun a=>by dsimp [B];exact_mod_cast window_card K (corner a) C)
    (Filter.Eventually.of_forall fun x=>observe_mem_window K (v x) (corner (g (w x))) C (by
      have he := norm_sub_le_norm_sub_add_norm_sub (v x) (y (w x)) (corner (g (w x)))
      exact he.trans ((add_le_add le_rfl (corner_close L (y (w x)) (hy x))).trans (hd x))))
  have hlog : log B=(Fintype.card J:ℝ)*log (2*C+1) := Real.log_pow _ _
  rw [hlog] at H
  exact (sub_le_iff_le_add').mpr (by simpa only [add_comm] using H)
#print axioms gain
end ConditionalPowers.FreshGridEntropy
