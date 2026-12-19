import PeakFlat.StoppedShiftLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! The product of the actual prefix-choice measures gives exactly
the finite positive kernel weights of the original probability recursion. -/
noncomputable section
namespace PeakFlat.DiscretePrefixIntegral
open MeasureTheory Measure Set Finset
open StoppedShiftLaw
open scoped ENNReal

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem indexLaw_singleton (p : J→ℝ≥0∞) (j : J) :
    indexLaw p {j}=p j := by
  classical
  rw [indexLaw,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq' Finset.univ j p,Finset.mem_univ,if_true]

variable {I : Type*} [Fintype I] {X : I→Type*} [∀ i,Fintype (X i)]
  [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSingletonClass (X i)]
local instance : DecidableEq I := Classical.decEq I

theorem indexLaw_pi_singleton (p : ∀ i,X i→ℝ≥0∞)
    (hn : ∀ i,∑ j,p i j=1) (f : ∀ i,X i) :
    (Measure.pi (fun i=>indexLaw (p i))) {f}=∏ i,p i (f i) := by
  letI (i : I) : IsProbabilityMeasure (indexLaw (p i)) := indexLaw_probability _ (hn i)
  have hSet : ({f} : Set (∀ i,X i))=Set.univ.pi (fun i=>{f i}) := by
    ext g
    simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies,funext_iff]
  rw [hSet,Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _=>indexLaw_singleton _ _)

theorem indexLaw_pi_integral (p : ∀ i,X i→ℝ≥0∞)
    (hn : ∀ i,∑ j,p i j=1) (F : (∀ i,X i)→ℝ) :
    ∫ f,F f ∂Measure.pi (fun i=>indexLaw (p i)) =
      ∑ f : (∀ i,X i),(∏ i,(p i (f i)).toReal)*F f := by
  let M := Measure.pi (fun i=>indexLaw (p i))
  letI (i : I) : IsProbabilityMeasure (indexLaw (p i)) := indexLaw_probability _ (hn i)
  have hI : Integrable F M := Integrable.of_finite
  rw [integral_countable hI,tsum_fintype]
  simp only [M,measureReal_def,indexLaw_pi_singleton p hn,ENNReal.toReal_prod,smul_eq_mul]

#print axioms indexLaw_pi_integral
end PeakFlat.DiscretePrefixIntegral
