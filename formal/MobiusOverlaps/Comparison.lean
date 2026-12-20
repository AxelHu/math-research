import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Uniform absolute continuity on arbitrary measurable spaces.
Testing against all measurable functions between zero and one
keeps the same constants when observations are randomized. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace MobiusOverlaps.Cuts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def Controls (P Q : Measure X) (D η : ℝ) : Prop :=
  ∀ f : X → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
    (∫⁻ x, f x ∂Q) ≤ ENNReal.ofReal D * (∫⁻ x, f x ∂P) + ENNReal.ofReal η

variable {P Q S : Measure X} {D E η δ : ℝ}

theorem Controls.trans (h : Controls P Q D η) (g : Controls Q S E δ)
    (he : 0 ≤ E) (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    Controls P S (E*D) (E*η+δ) := by
  intro f hf one
  refine (g f hf one).trans ?_
  refine le_trans (b := ENNReal.ofReal E *
    (ENNReal.ofReal D * (∫⁻ x, f x ∂P) + ENNReal.ofReal η) + ENNReal.ofReal δ) ?_ ?_
  · gcongr
    exact h f hf one
  apply le_of_eq
  rw [mul_add,←mul_assoc,add_assoc,ENNReal.ofReal_mul he,
    ENNReal.ofReal_add (mul_nonneg he hη) hδ,ENNReal.ofReal_mul he]

theorem Controls.map (h : Controls P Q D η) {g : X → Y} (hg : Measurable g) :
    Controls (P.map g) (Q.map g) D η := by
  intro f hf one
  rw [lintegral_map hf hg,lintegral_map hf hg]
  exact h _ (hf.comp hg) (fun x => one (g x))

theorem Controls.event [IsFiniteMeasure P] (h : Controls P Q D η)
    (hd : 0 ≤ D) (he : 0 ≤ η) {A : Set X} (ha : MeasurableSet A) :
    Q.real A ≤ D * P.real A + η := by
  have a := h (A.indicator (fun _ => 1))
    (measurable_const.indicator ha) (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  rw [lintegral_indicator ha,lintegral_indicator ha,setLIntegral_one,setLIntegral_one] at a
  have b := ENNReal.toReal_mono (by finiteness) a
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal he] at b
  exact b

end MobiusOverlaps.Cuts
