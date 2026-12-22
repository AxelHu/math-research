import CutOverlaps.StepAverage
import CutOverlaps.AngleAtoms

/-! Overlapping integer windows for a discrete input. No moment bound or
upper bound on the number of occupied cells is needed. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step
open Cells Dictionary

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℤ)

def window (x : X → ℤ) (d : ℕ) (z : ℤ) := {y | z-d < x y ∧ x y ≤ z}

def mass (d : ℕ) (z : ℤ) := μ.real (window x d z)

def fraction (d : ℕ) (z : ℤ) :=
  mass μ x d (z-d) / mass μ x (d+d) z

theorem mass_add (d : ℕ) (z : ℤ) :
    mass μ x (d+d) z = mass μ x d z + mass μ x d (z-d) := by
  have e : window x (d+d) z = window x d z ∪ window x d (z-d) := by
    ext y
    simp only [window,mem_setOf_eq,mem_union,Nat.cast_add]
    omega
  have h : Disjoint (window x d z) (window x d (z-d)) :=
    Set.disjoint_left.mpr fun _ i j => i.1.not_ge j.2
  unfold mass
  rw [e, measureReal_union h (Set.to_countable _).measurableSet]

theorem fraction_mem (d : ℕ) (z : ℤ) : fraction μ x d z ∈ Icc 0 1 := by
  unfold fraction
  rw [mass_add]
  have l : 0 ≤ mass μ x d z := measureReal_nonneg
  have r : 0 ≤ mass μ x d (z-d) := measureReal_nonneg
  refine ⟨div_nonneg r (add_nonneg l r),?_⟩
  rcases (add_nonneg l r).eq_or_lt with e|p
  · rw [← e,div_zero]; exact zero_le_one
  exact (div_le_one p).mpr (le_add_of_nonneg_left l)

theorem mass_live {i d : ℕ} {y : X} (hi : i < d)
    (h : 0 < μ.real ((label x).atPoint y)) :
    0 < mass μ x d (x y+i) := by
  refine h.trans_le (measureReal_mono ?_)
  intro t ht
  change x t = x y at ht
  show x y + (i:ℤ) - d < x t ∧ x t ≤ x y + i
  omega

def potential (d : ℕ) (z : ℤ) :=
  average d (fun t => Real.log (mass μ x d t)) z

omit [MeasurableSingletonClass X] [Finite X] in
theorem potential_nonpos (d : ℕ) (z : ℤ) : potential μ x d z ≤ 0 := by
  unfold potential average
  exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun _ _ =>
    Real.log_nonpos measureReal_nonneg measureReal_le_one) (by positivity)

theorem initial :
    (∫ y, potential μ x 1 (x y) ∂μ) = -Dictionary.price μ x * Real.log 2 := by
  have eq (z : ℤ) : window x 1 z = {y | x y = z} := by
    ext y
    simp only [window,mem_setOf_eq,Nat.cast_one]
    omega
  rw [Dictionary.price,entropy,setIntegral_univ,← integral_neg,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [potential,average,Finset.sum_range_one,Nat.cast_zero,add_zero,Nat.cast_one,
    div_one,mass,eq,score,pointCost,pair_unit,blank_at,univ_inter,probReal_univ,bits,
    Real.log_one,neg_zero,zero_div,sub_zero,neg_div,neg_neg,div_mul_cancel₀ _ log_two_pos.ne']
  rfl

end CutOverlaps.Step
