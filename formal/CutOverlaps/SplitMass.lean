import CutOverlaps.BookResult
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Finite probabilities on actual sample indices. The
weights and Shannon entropies are read directly from the
underlying measure. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Law

variable {E : Type*} (p : Law E)

def weight (i : Fin p.size) := p.mass.real {i}

theorem positive (i : Fin p.size) : 0 < p.weight i :=
  ENNReal.toReal_pos (p.full i).ne' (measure_ne_top _ _)

theorem integrate (f : Fin p.size → ℝ) :
    (∫ x, f x ∂p.mass) = ∑ i, p.weight i*f i := by
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun _ _ => smul_eq_mul _ _

theorem one : ∑ i, p.weight i = 1 := by
  have h := p.integrate (fun _ => 1)
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using h.symm

def fiber (i : Fin p.size) := p.mass.real {j | p.value j = p.value i}

theorem fiber_positive (i : Fin p.size) : 0 < p.fiber i :=
  (p.positive i).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr rfl))

theorem formula :
    p.information = ∑ i, p.weight i*bits (p.fiber i) := by
  unfold information price Cells.entropy
  rw [Measure.restrict_univ,p.integrate]
  refine sum_congr rfl ?_
  intro i _
  simp only [Cells.score,Cells.pointCost,Cells.pair,Cells.blank_at,Set.univ_inter,
    probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  rfl

theorem fiber_sum (i : Fin p.size) :
    p.fiber i = ∑ j, if p.value j = p.value i then p.weight j else 0 := by
  classical
  let S := {j | p.value j = p.value i}
  have h := p.integrate (S.indicator (fun _ => 1))
  rw [integral_indicator (Set.to_countable S).measurableSet,setIntegral_const,smul_eq_mul,
    mul_one] at h
  refine h.trans (sum_congr rfl ?_)
  intro j _
  simp only [Set.indicator,S,Set.mem_setOf_eq,mul_ite,mul_one,mul_zero]

end CutOverlaps.Dictionary.Law
