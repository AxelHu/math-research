import CutOverlaps.GroupGainHypothesis

/-! Sample one of two prescribed middle words by conditioning the
ordinary word marginal. The two weights need not be equal, and they
remain fixed when the precision and all surrounding lengths change. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped ENNReal
namespace CutOverlaps.GroupGain
open Angles

variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Finite U]
  (p : Process U) {l : ℕ} (W : Bool → Word U l)

def weight (i : Bool) := marginal p l {W i}

def kept := weight p W false + weight p W true

def selectorLaw : Measure Bool := (kept p W)⁻¹ •
  (weight p W false • Measure.dirac false + weight p W true • Measure.dirac true)

omit [MeasurableSingletonClass U] [Finite U] in
theorem selector_atom (i : Bool) : selectorLaw p W {i} = (kept p W)⁻¹ * weight p W i := by
  cases i <;> simp [selectorLaw]

omit [MeasurableSingletonClass U] [Finite U] in
theorem kept_ne_top : kept p W ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩

theorem weight_pos (hp : p.Positive) (i : Bool) : 0 < weight p W i := by
  rw [weight,marginal,Measure.map_apply (measurable_block _ _) (measurableSet_singleton _)]
  exact ENNReal.toReal_pos_iff.mp (p.cylinder_pos hp (W i)) |>.1

theorem kept_pos (hp : p.Positive) : 0 < kept p W :=
  (weight_pos p W hp false).trans_le le_self_add

theorem selector_prob (hp : p.Positive) : IsProbabilityMeasure (selectorLaw p W) := by
  constructor
  have e : (univ : Set Bool) = {false} ∪ {true} := by ext i; cases i <;> simp
  rw [e,measure_union (by simp) (measurableSet_singleton _),selector_atom,selector_atom,
    ← mul_add]
  exact ENNReal.inv_mul_cancel (kept_pos p W hp).ne' (kept_ne_top p W)

theorem selector_pos (hp : p.Positive) (i : Bool) : 0 < (selectorLaw p W).real {i} := by
  haveI := selector_prob p W hp
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [selector_atom]
  exact mul_ne_zero (ENNReal.inv_pos.mpr (kept_ne_top p W)).ne' (weight_pos p W hp i).ne'

theorem recover_weight (hp : p.Positive) (i : Bool) :
    kept p W * selectorLaw p W {i} = marginal p l {W i} := by
  rw [selector_atom,←mul_assoc,ENNReal.mul_inv_cancel (kept_pos p W hp).ne' (kept_ne_top p W),
    one_mul]
  rfl

end CutOverlaps.GroupGain
