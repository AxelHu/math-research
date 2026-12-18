import MultiplicativeConvolutions.FiniteCoarseFineEntropy
import MultiplicativeConvolutions.ShiftedGridBoundary
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy of an actual finite grid-valued observation of a probability
law, with exact probability weights and a measurable parameterized
family (state, observation, and shift may all be parameters). -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteGridObservationEntropy

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I]

abbrev GridCoordinate (K : ℕ) := ↥(Finset.Icc (-(K:ℤ)) (K:ℤ))
abbrev GridWord (I : Type*) (K : ℕ) := I→GridCoordinate K

def clipCoordinate (K : ℕ) (u : ℤ) : GridCoordinate K :=
  ⟨max (-(K:ℤ)) (min (K:ℤ) u),Finset.mem_Icc.mpr ⟨le_max_left _ _,
    max_le (by omega) (min_le_left _ _)⟩⟩

def floorWord (K : ℕ) (x : I→ℝ) : GridWord I K :=
  fun i=>clipCoordinate K ⌊x i⌋

theorem clipCoordinate_of_mem (K : ℕ) {u : ℤ} (h : -(K:ℤ)≤u ∧ u≤(K:ℤ)) :
    (clipCoordinate K u).val=u := by
  simp only [clipCoordinate,min_eq_right h.2,max_eq_right h.1]

omit [Fintype I] in
theorem clipped_grid_matches (K : ℕ) (x : I→ℝ)
    (hx : ∀ i,-(K:ℝ)≤x i ∧ x i≤(K:ℝ)) (i : I) :
    (floorWord K x i).val=⌊x i⌋ := by
  apply clipCoordinate_of_mem
  exact ⟨Int.le_floor.mpr (by exact_mod_cast (hx i).1),
    Int.floor_le_floor (show x i≤((K:ℤ):ℝ) by exact_mod_cast (hx i).2) |>.trans_eq (by simp)⟩

instance gridCoordinateSpace (K : ℕ) : MeasurableSpace (GridCoordinate K) := ⊤
instance gridCoordinateSingletons (K : ℕ) : MeasurableSingletonClass (GridCoordinate K) := by
  constructor
  intro a
  exact trivial

omit [Fintype I] in
theorem measurable_floorWord (K : ℕ) : Measurable (floorWord K : (I→ℝ)→GridWord I K) :=
  measurable_pi_lambda _ fun i=>(measurable_of_countable (clipCoordinate K)).comp
    (Int.measurable_floor.comp (measurable_pi_apply i))

theorem card_gridWord (K : ℕ) : Fintype.card (GridWord I K)=(2*K+1)^(Fintype.card I) := by
  rw [Fintype.card_fun,Fintype.card_coe,Int.card_Icc]
  congr 1
  omega

variable {X A Θ : Type*} [MeasurableSpace X] [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace Θ]

def obsWeight (Q : Measure X) (label : X→A) (a : A) : ℝ :=
  (Q (label ⁻¹' {a})).toReal

def obsEntropy (Q : Measure X) (label : X→A) : ℝ :=
  entropy (obsWeight Q label)

theorem obsWeight_sum (Q : Measure X) [IsProbabilityMeasure Q] (label : X→A)
    (hL : Measurable label) : ∑ a,obsWeight Q label a=1 := by
  let R := Q.map label
  have h (a : A) : obsWeight Q label a=(R {a}).toReal := by
    unfold obsWeight R
    rw [Measure.map_apply hL (measurableSet_singleton _)]
  letI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map hL.aemeasurable
  simp_rw [h]
  rw [←ENNReal.toReal_sum (fun a _=>measure_ne_top R {a}),sum_measure_singleton]
  simp

theorem obsEntropy_le_log (Q : Measure X) [IsProbabilityMeasure Q] (label : X→A)
    (hL : Measurable label) : obsEntropy Q label≤Real.log (Fintype.card A) := by
  have h := entropy_le_log_supported (obsWeight Q label) (fun _=>ENNReal.toReal_nonneg)
    (obsWeight_sum Q label hL) Finset.univ (fun a ha=>by simp at ha)
  simpa [obsEntropy] using h

omit [Fintype A] in
theorem obsWeight_eq_lintegral (Q : Measure X) (label : X→A) (hL : Measurable label) (a : A) :
    obsWeight Q label a=(∫⁻ x,if label x=a then (1:ℝ≥0∞) else 0 ∂Q).toReal := by
  unfold obsWeight
  have he : (fun x=>if label x=a then (1:ℝ≥0∞) else 0)=
      (label ⁻¹' {a}).indicator fun _=>1 := by
    funext x
    simp [indicator_apply]
  rw [he,lintegral_indicator_const (hL (measurableSet_singleton _)),one_mul]

omit [Fintype A] in
theorem measurable_parametric_obsWeight (Q : Measure X) [SFinite Q] (label : Θ×X→A)
    (hL : Measurable label) (a : A) :
    Measurable (fun θ=>obsWeight Q (fun x=>label (θ,x)) a) := by
  have hh (θ : Θ) := obsWeight_eq_lintegral Q (fun x=>label (θ,x))
    (hL.comp (measurable_const.prodMk measurable_id)) a
  simp_rw [hh]
  apply ENNReal.measurable_toReal.comp
  apply Measurable.lintegral_prod_right
  exact Measurable.ite (hL (measurableSet_singleton _)) measurable_const measurable_const

theorem measurable_parametric_obsEntropy (Q : Measure X) [SFinite Q] (label : Θ×X→A)
    (hL : Measurable label) :
    Measurable (fun θ=>obsEntropy Q (fun x=>label (θ,x))) := by
  unfold obsEntropy entropy
  apply Finset.measurable_sum
  intro a _
  exact Real.continuous_negMulLog.measurable.comp (measurable_parametric_obsWeight Q label hL a)

end MultiplicativeConvolutions.FiniteGridObservationEntropy
