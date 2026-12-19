import ConditionalPowers.StoppedCellWeights
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedDoubleDeletion
open StoppedCellWeights
variable {I J X V : Type*} [Fintype I] [Fintype J] [DecidableEq J] [MeasurableSpace X] [MeasurableSpace V]

def mixture (w : I→ℝ) (τ : Measure X) (F : I→X→V) : Measure V :=
    ∑ i,ENNReal.ofReal (w i) • τ.map (F i)

def remainder (p h : I→ℝ) (ξ τ : Measure X) (F : I→X→V) :=
    mixture (fun i=>p i-h i) ξ F + mixture h (ξ-τ) F

theorem mass (w : I→ℝ) (hw : ∀ i,0≤w i) (τ : Measure X) (F : I→X→V) (hm : ∀ i,Measurable (F i)) :
    mixture w τ F univ=ENNReal.ofReal (∑ i,w i)*τ univ := by
  simp only [mixture,Measure.finset_sum_apply,Measure.smul_apply,Measure.map_apply (hm _) MeasurableSet.univ,
    preimage_univ,smul_eq_mul,← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i _=>hw i)]

/-- Exact observed mixture from initial cell probabilities, positively retained
cells, and a positive remainder accounting separately for BOTH deletions. -/
theorem split (label : I→J) (p h : I→ℝ) (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i)
    (hle : ∀ i,h i≤p i) (ξ τ : Measure X) [IsFiniteMeasure τ] (hτ : τ≤ξ)
    (F : I→X→V) (hm : ∀ i,Measurable (F i)) :
    mixture p ξ F=(∑ j,ENNReal.ofReal (initial label p j) • mixture (kept label p h j) τ F)+remainder p h ξ τ F := by
  have hξ : τ+(ξ-τ)=ξ := by rw [add_comm,Measure.sub_add_cancel_of_le hτ]
  have hp' (i : I) : ENNReal.ofReal (h i)+ENNReal.ofReal (p i-h i)=ENNReal.ofReal (p i) := by
    rw [←ENNReal.ofReal_add (hh i) (sub_nonneg.mpr (hle i)),add_sub_cancel]
  change _=(∑ j,ENNReal.ofReal (initial label p j) • (∑ i,ENNReal.ofReal (kept label p h j i) • τ.map (F i)))+_
  rw [cells label p h hp hh hle]
  simp only [mixture,remainder,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (ENNReal.ofReal (h i)+ENNReal.ofReal (p i-h i)) • ξ.map (F i) := by rw [hp']
    _ = ENNReal.ofReal (h i) • (τ.map (F i)+(ξ-τ).map (F i))+
        ENNReal.ofReal (p i-h i) • ξ.map (F i) := by rw [add_smul,←Measure.map_add _ _ (hm i),hξ]
    _ = _ := by rw [smul_add];abel

/-- Uniform in the observation, with the discarded prefixes at their original
weights and the missing tail mass paid only by surviving prefixes. -/
theorem remainder_mass (p h : I→ℝ) (hh : ∀ i,0≤h i) (hle : ∀ i,h i≤p i)
    (ht : ∑ i,h i≤1) (ξ τ : Measure X) [IsProbabilityMeasure ξ] [IsFiniteMeasure τ] (hτ : τ≤ξ)
    (F : I→X→V) (hm : ∀ i,Measurable (F i)) :
    remainder p h ξ τ F univ ≤ ENNReal.ofReal (∑ i,(p i-h i))+(1-τ univ) := by
  have hsum : ENNReal.ofReal (∑ i,h i)≤1 := ENNReal.ofReal_le_one.mpr ht
  rw [remainder,Measure.add_apply,mass _ (fun i=>sub_nonneg.mpr (hle i)) _ F hm,mass h hh _ F hm,
    Measure.sub_apply MeasurableSet.univ hτ,measure_univ,mul_one]
  exact add_le_add le_rfl (mul_le_of_le_one_left' hsum)

#print axioms split
#print axioms remainder_mass
end ConditionalPowers.StoppedDoubleDeletion
