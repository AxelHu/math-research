import MultiplicativeConvolutions.ActualAffineCalendarCoding

/-! Actual matrix readout of the compact signed clock and original coding.
Uniform bounds depend only on matrix coefficients and system diameters,
not on the stop time or the realized calendar. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockMatrixObservations

open Filter MeasureTheory Set
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}

def matrixRead (P : J→I→ℝ) (u : I→ℝ) (j : J) : ℝ := ∑ i,P j i*u i

theorem matrixRead_add_scaled (P : J→I→ℝ) (u v : I→ℝ) (r : ℝ) (j : J) :
    matrixRead P (fun i=>u i+r*v i) j=matrixRead P u j+r*matrixRead P v j := by
  unfold matrixRead
  simp_rw [mul_add,Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem measurable_matrixRead (P : J→I→ℝ) : Measurable (matrixRead P) := by
  apply measurable_pi_lambda
  intro j
  exact Finset.measurable_sum _ fun i _=>measurable_const.mul (measurable_pi_apply i)

def obs (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I) (x : Letters m) : J→ℝ :=
  matrixRead P (centeredObserved C c₀ x)

theorem measurable_obs (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) :
    Measurable (fun p : State I×Letters m=>obs P C p.1 p.2) := by
  apply (measurable_matrixRead P).comp
  apply measurable_pi_lambda
  intro i
  have h1 : Measurable (fun p : State I×Letters m=>(p.1 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun p : State I×Letters m=>fun j=>p.2 (i,j)) :=
    measurable_pi_lambda _ fun j=>(measurable_pi_apply (i,j)).comp measurable_snd
  exact h1.mul (((C i).code_measurable.comp h2).sub_const _)

def diameterBudget (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (j : J) : ℝ :=
  ∑ i, |P j i| * (C i).D

def validSlope (c₀ : State I) : Prop := ∀ i,|(c₀ i).2|=Real.exp (-(c₀ i).1)

omit [Fintype I] in
theorem actual_advance_validSlope (s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ}
    (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j)
    (t : ℝ) (c₀ : State I) (hc : validSlope c₀) (x : Path m) :
    validSlope (advance s ha hD t c₀ x) := by
  intro i
  unfold advance
  dsimp only
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos t),hc i,prefix_abs_slope (s i) (hs i),←Real.exp_add,←Real.exp_add]
  congr 1
  ring

omit [Fintype I] in
theorem actual_advance_nonnegativeDelay (s : ∀ i,Fin (m i)→ℝ) {a : ℝ}
    (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j)
    (t : ℝ) (c₀ : State I) (x : Path m) : ∀ i,0≤(advance s ha hD t c₀ x i).1 := by
  intro i
  have h := firstCut_reaches (clockDuration (s i)) ha (hD i) (x i) (t-(c₀ i).1)
  unfold advance stateCut
  dsimp only
  linarith only [h]

omit [Fintype I] in
theorem actual_advance_slope_le_one (s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ}
    (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j)
    (t : ℝ) (c₀ : State I) (hc : validSlope c₀) (x : Path m) :
    ∀ i,|(advance s ha hD t c₀ x i).2|≤1 := by
  intro i
  rw [actual_advance_validSlope s hs ha hD t c₀ hc x i,←Real.exp_zero,Real.exp_le_exp]
  exact neg_nonpos.mpr (actual_advance_nonnegativeDelay s ha hD t c₀ x i)

theorem readout_bound (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I)
    (hc : ∀ i,|(c₀ i).2|≤1) (x : Letters m) (j : J) :
    |obs P C c₀ x j|≤diameterBudget P C j := by
  unfold obs matrixRead diameterBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [centeredObserved,abs_mul]
  have hDist := (C i).diameter_bound ((C i).code (fun j=>x (i,j))) ((C i).code_mem (fun j=>x (i,j)))
    (C i).center (C i).center_mem
  rw [Real.dist_eq] at hDist
  exact (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans (by simpa only [one_mul] using hDist)

theorem prefix_center_bound [∀ i,NeZero (m i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I)
    (hc : ∀ i,|(c₀ i).2|≤1) {n : I→ℕ} (w : Prefix n (fun i=>Fin (m i))) (j : J) :
    |matrixRead P (centerFromWord C c₀ w) j|≤diameterBudget P C j := by
  unfold matrixRead diameterBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [centerFromWord,abs_mul]
  have hMem := prefix_stays (C i).S (n i) (extendCutWord w i) (C i).center_mem
  have hDist := (C i).diameter_bound _ hMem _ (C i).center_mem
  rw [Real.dist_eq] at hDist
  exact (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans (by simpa only [one_mul] using hDist)

end MultiplicativeConvolutions.ClockMatrixObservations
