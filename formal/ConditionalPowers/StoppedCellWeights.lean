import ConditionalPowers.BandFiniteMixture
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ConditionalPowers.StoppedCellWeights
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def initial (label : I→J) (p : I→ℝ) (j : J) := ∑ i, if label i=j then p i else 0

def kept (label : I→J) (p h : I→ℝ) (j : J) (i : I) :=
  if label i=j then h i/initial label p j else 0

omit [Fintype J] in
theorem initial_nonneg (label : I→J) (p : I→ℝ) (hp : ∀ i,0≤p i) (j : J) :
    0≤ initial label p j := by
  unfold initial
  exact Finset.sum_nonneg fun i _=>by exact ite_nonneg (hp i) le_rfl

omit [Fintype J] in
theorem weight_le (label : I→J) (p : I→ℝ) (hp : ∀ i,0≤p i) (i : I) :
    p i ≤ initial label p (label i) := by
  have H := Finset.single_le_sum (f:=fun k:I=>if label k=label i then p k else 0)
    (fun k _=>ite_nonneg (hp k) le_rfl) (Finset.mem_univ i)
  simpa only [if_pos rfl] using H

theorem total_initial (label : I→J) (p : I→ℝ) : ∑ j,initial label p j = ∑ i,p i := by
  simp only [initial]
  rw [Finset.sum_comm]
  simp

omit [Fintype J] in
theorem original_factor (label : I→J) (p h : I→ℝ) (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i)
    (hle : ∀ i,h i≤p i) (j : J) (i : I) :
    initial label p j * kept label p h j i = if label i=j then h i else 0 := by
  by_cases e : label i=j
  · subst j
    simp only [kept,↓reduceIte]
    by_cases hq : initial label p (label i)=0
    · have h0 : h i=0 := le_antisymm ((hle i).trans ((weight_le label p hp i).trans_eq hq)) (hh i)
      simp [h0]
    · field_simp
  · simp [kept,e]

omit [Fintype J] in
theorem kept_nonneg (label : I→J) (p h : I→ℝ) (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i) (j : J) (i : I) :
    0≤kept label p h j i := by unfold kept;exact ite_nonneg (div_nonneg (hh i) (initial_nonneg label p hp j)) le_rfl

omit [Fintype J] in
/-- The cell weights are divided by the BEFORE-deletion mass, not by the
surviving mass. Thus they can sum to strictly less than one. -/
theorem kept_le_one (label : I→J) (p h : I→ℝ) (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i)
    (hle : ∀ i,h i≤p i) (j : J) : ∑ i,kept label p h j i≤1 := by
  by_cases e : initial label p j=0
  · simp [kept,e]
  · have hq : 0< initial label p j := lt_of_le_of_ne (initial_nonneg label p hp j) (Ne.symm e)
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [mul_one,Finset.mul_sum]
    simp_rw [original_factor label p h hp hh hle]
    unfold initial
    exact Finset.sum_le_sum fun i _=>by split_ifs <;> simp [hle]

/-- Exact sum of retained observed measures, including zero-probability cells. -/
theorem cells {X : Type*} [MeasurableSpace X] (label : I→J) (p h : I→ℝ)
    (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i) (hle : ∀ i,h i≤p i) (ν : I→Measure X) :
    (∑ j,ENNReal.ofReal (initial label p j) •
       (∑ i,ENNReal.ofReal (kept label p h j i) • ν i)) =
      ∑ i,ENNReal.ofReal (h i) • ν i := by
  simp only [Finset.smul_sum,smul_smul,←ENNReal.ofReal_mul (initial_nonneg label p hp _),
    original_factor label p h hp hh hle]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  classical
  simp only [apply_ite ENNReal.ofReal,ENNReal.ofReal_zero,ite_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

#print axioms cells
end ConditionalPowers.StoppedCellWeights
