import MultiplicativeConvolutions.FiniteExactEntropyAgreement

/-! Bounded real observations use actual finite dyadic labels, with
no clipping of possible observations. Their finite information
increases to exact observation information, and any measurable
quantization of the exact observer cannot give more information. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicFiniteInformation

open Set Filter MeasureTheory Topology
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.DyadicObservationFiltration
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteExactEntropyAgreement
open MultiplicativeConvolutions.StoppedPrefixGridInformation

variable {X I : Type*} [MeasurableSpace X]

def finiteDyadic (U : X→I→ℝ) (K n : ℕ) (x : X) : GridWord I (K*2^n) :=
  floorWord (K*2^n) (fun i=>(2:ℝ)^n*U x i)

theorem measurable_finiteDyadic (U : X→I→ℝ) (hU : Measurable U) (K n : ℕ) :
    Measurable (finiteDyadic U K n) :=
  (measurable_floorWord _).comp (measurable_pi_lambda _ fun i=>
    measurable_const.mul ((measurable_pi_apply i).comp hU))

omit [MeasurableSpace X] in
theorem finiteDyadic_sigma (U : X→I→ℝ) (K n : ℕ)
    (hB : ∀ x i, -(K:ℝ)≤U x i ∧ U x i≤(K:ℝ)) :
    MeasurableSpace.comap (finiteDyadic U K n) inferInstance=gridSigma U n := by
  let L := K*2^n
  have hEq : (fun x i=>(finiteDyadic U K n x i).val)=grid U n := by
    funext x i
    change (floorWord L (fun i=>(2:ℝ)^n*U x i) i).val=_
    apply clipped_grid_matches
    intro j
    have hp : 0≤(2:ℝ)^n := by positivity
    have hl : (L:ℝ)=(2:ℝ)^n*K := by push_cast [L]; ring
    rw [hl,←mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (hB x j).1 hp,
      mul_le_mul_of_nonneg_left (hB x j).2 hp⟩
  have hBack : (fun q : I→ℤ=>fun i=>clipCoordinate L (q i)) ∘ grid U n=finiteDyadic U K n := rfl
  apply le_antisymm
  · have hm : Measurable (fun q : I→ℤ=>fun i=>clipCoordinate L (q i)) :=
      measurable_pi_lambda _ (fun i=>(measurable_of_countable (clipCoordinate L)).comp (measurable_pi_apply i))
    rw [←hBack]
    exact (hm.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have hm : Measurable (fun q : GridWord I L=>fun i=>(q i).val) :=
      measurable_pi_lambda _ (fun i=>(measurable_of_countable (fun p : GridCoordinate L=>p.val)).comp
        (measurable_pi_apply i))
    unfold gridSigma
    rw [←hEq]
    exact (hm.comp (Measurable.of_comap_le le_rfl)).comap_le

variable {A B : Type*} [Fintype I]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  (Q : Measure X) [IsProbabilityMeasure Q]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem dyadic_finiteInformation_tendsto (U : X→I→ℝ) (hU : Measurable U) (K : ℕ)
    (hB : ∀ x i, -(K:ℝ)≤U x i ∧ U x i≤(K:ℝ)) (W : X→A) (hW : Measurable W) :
    Tendsto (fun n=>finiteInformation Q W (finiteDyadic U K n)) atTop
      (𝓝 (labelInformation Q (MeasurableSpace.comap U inferInstance) W)) := by
  convert dyadic_labelInformation_tendsto Q U hU W hW using 1
  funext n
  rw [←finiteDyadic_sigma U K n hB,labelInformation_finiteLabel_eq Q _ (measurable_finiteDyadic U hU K n) W hW]

omit [Fintype I] in
theorem quantization_information_le_exact (U : X→I→ℝ) (hU : Measurable U)
    (G : (I→ℝ)→B) (hG : Measurable G) (W : X→A) (hW : Measurable W) :
    finiteInformation Q W (G ∘ U)≤labelInformation Q (MeasurableSpace.comap U inferInstance) W := by
  rw [←labelInformation_finiteLabel_eq Q _ (hG.comp hU) W hW]
  have h : Measurable[MeasurableSpace.comap U inferInstance] (G ∘ U) :=
    hG.comp (Measurable.of_comap_le le_rfl)
  exact labelInformation_mono Q h.comap_le hU.comap_le W hW

end MultiplicativeConvolutions.DyadicFiniteInformation
