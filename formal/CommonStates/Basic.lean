import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-!
# Two readings of a common state

The joint law and the independent law live on the same measurable space.
Their relationship is a density identity on *all* measurable sets.
No discreteness assumption on the sample space or finiteness assumption
on the state space is made.
-/

noncomputable section

namespace CommonStates

universe u v

structure Experiment (Ω : Type u) (S : Type v) [MeasurableSpace Ω] [MeasurableSpace S] where
  p : Measure Ω
  q : Measure Ω
  probP : IsProbabilityMeasure p
  probQ : IsProbabilityMeasure q
  left : Ω → S
  right : Ω → S
  mLeft : Measurable left
  mRight : Measurable right
  agree : left =ᵐ[p] right
  independent : IndepFun left right q
  sameLeft : ∀ s : S, q.real (left ⁻¹' {s}) = p.real (left ⁻¹' {s})
  sameRight : ∀ s : S, q.real (right ⁻¹' {s}) = p.real (left ⁻¹' {s})

attribute [instance] Experiment.probP Experiment.probQ

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

structure Density (e : Experiment Ω S) where
  h : Ω → ℝ
  nonneg : ∀ᵐ x ∂e.q, 0 ≤ h x
  integrable : Integrable h e.q
  represent : ∀ A : Set Ω, MeasurableSet A → (∫ x in A, h x ∂e.q) = e.p.real A

namespace Experiment

variable (e : Experiment Ω S)

def mass (s : S) : ℝ := e.p.real (e.left ⁻¹' {s})

def positive : Set S := {s | 0 < e.mass s}

def cell (s : S) : Set Ω := (e.left ⁻¹' {s}) ∩ (e.right ⁻¹' {s})

def diagonal (J : Finset S) (x : Ω) : ℝ :=
  ∑ s ∈ J, (e.cell s).indicator (fun _ => (e.mass s)⁻¹) x

theorem mem_cell {x : Ω} {s : S} :
    x ∈ e.cell s ↔ e.left x = s ∧ e.right x = s := Iff.rfl

theorem mass_nonneg (s : S) : 0 ≤ e.mass s := measureReal_nonneg

theorem mass_cell_p (s : S) : e.p.real (e.cell s) = e.mass s := by
  apply measureReal_congr
  filter_upwards [e.agree] with x hx
  change (e.left x = s ∧ e.right x = s) = (e.left x = s)
  simp [hx]

theorem cell_disjoint {s t : S} (hst : s ≠ t) : Disjoint (e.cell s) (e.cell t) := by
  refine Set.disjoint_left.mpr ?_
  intro x hs ht
  exact hst ((e.mem_cell.mp hs).1.symm.trans (e.mem_cell.mp ht).1)

variable [MeasurableSingletonClass S]

theorem measurable_cell (s : S) : MeasurableSet (e.cell s) :=
  (e.mLeft (measurableSet_singleton s)).inter (e.mRight (measurableSet_singleton s))

theorem mass_cell_q (s : S) : e.q.real (e.cell s) = e.mass s ^ 2 := by
  have hi := e.independent.measure_inter_preimage_eq_mul {s} {s}
    (measurableSet_singleton s) (measurableSet_singleton s)
  unfold cell
  rw [measureReal_def, hi, ENNReal.toReal_mul]
  change e.q.real (e.left ⁻¹' {s}) * e.q.real (e.right ⁻¹' {s}) = _
  rw [e.sameLeft, e.sameRight, pow_two]
  rfl

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e)

def energy : ℝ := ∫ x, d.h x ^ 2 ∂e.q

theorem cell_integral [MeasurableSingletonClass S] (s : S) :
    (∫ x in e.cell s, d.h x ∂e.q) = e.mass s :=
  (d.represent _ (e.measurable_cell s)).trans (e.mass_cell_p s)

end Density

end CommonStates
