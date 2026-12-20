import SliceOscillations.WindowIntegral

/-! Closed-window bounds hold simultaneously. The outer approximating
family consists of complements of finite unions of basic open sets. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.WindowDensity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Envelope WindowIntegral GPCountBasis ProbabilityTheory

variable {v : Circle}

theorem set_bound (same : ∀ k, intensity (v * spin k) = intensity v)
    {U : Set ℂ} (cu : IsClosed U) {A : Set ℝ} (ma : MeasurableSet A) :
    ∫⁻ y in A, high v y U ≤ intensity v * (tiny.natural.restrict U).map (project v) A := by
  let η := volume.withDensity (fun y => high v y U)
  haveI : IsFiniteMeasure η := by
    constructor
    unfold η
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun y => high_mono v y (subset_univ U))
      (Envelope.finite v).lt_top
  rw [← withDensity_apply _ ma]
  change η A ≤ _
  rw [ma.measure_eq_iSup_isCompact η]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun cp => ?_
  unfold η
  rw [withDensity_apply _ cp.measurableSet]
  exact (WindowIntegral.closed v same cu cp.isClosed).trans
    (mul_le_mul_of_nonneg_left (measure_mono sub) (zero_le _))

theorem one (ac : sigma v ≪ volume) (same : ∀ k, intensity (v * spin k) = intensity v)
    {U : Set ℂ} (cu : IsClosed U) :
    ∀ᵐ y ∂volume, high v y U ≤ intensity v * (sigma v).rnDeriv volume y * κ v y U := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_slice v cu)
    (fun A ma _ => ?_)
  have m := (Measure.measurable_rnDeriv (sigma v) volume).mul
    (Kernel.measurable_coe (κ v) cu.measurableSet)
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _ m,GPCountOscillation.disintegrate ac cu.measurableSet ma]
  exact set_bound same cu ma

theorem complement (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℝ≥0∞) {U : Set ℂ} (ma : MeasurableSet U) : c * μ U + c * μ Uᶜ = c := by
  rw [← mul_add,measure_add_measure_compl ma,measure_univ,mul_one]

theorem extend (v : Circle) (y : ℝ) {c : ℝ≥0∞} (fin : c ≠ ∞)
    (all : ∀ F : Finset Basic, high v y (patch F)ᶜ ≤ c * κ v y (patch F)ᶜ)
    {U : Set ℂ} (cu : IsClosed U) : high v y U ≤ c * κ v y U := by
  let T := {K : Set ℂ // K ⊆ Uᶜ ∧ IsCompact K}
  haveI : Nonempty T := ⟨⟨∅,empty_subset _,isCompact_empty⟩⟩
  have eq : κ v y Uᶜ = ⨆ K : T, κ v y K.val := by
    refine le_antisymm ?_ (iSup_le fun K => measure_mono K.property.1)
    rw [cu.isOpen_compl.measure_eq_iSup_isCompact (κ v y)]
    exact iSup_le fun K => iSup_le fun sub => iSup_le fun cp =>
      le_iSup_of_le (⟨K,sub,cp⟩ : T) le_rfl
  refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top fin
    (measure_ne_top (κ v y) Uᶜ))).mp ?_
  rw [complement _ _ cu.measurableSet,eq,ENNReal.mul_iSup,ENNReal.add_iSup]
  refine iSup_le fun K => ?_
  obtain ⟨F,a,b⟩ := enclose cu.isOpen_compl K.property.1 K.property.2
  have sub : U ⊆ (patch F)ᶜ := fun _ hu hv => b hv hu
  refine (add_le_add ((high_mono v y sub).trans (all F))
    (mul_le_mul_of_nonneg_left (measure_mono a) (zero_le _))).trans_eq ?_
  rw [add_comm,complement _ _ (patch_open F).measurableSet]

theorem all_closed (ac : sigma v ≪ volume)
    (same : ∀ k, intensity (v * spin k) = intensity v) :
    ∀ᵐ y ∂volume, ∀ U : Set ℂ, IsClosed U →
      high v y U ≤ intensity v * (sigma v).rnDeriv volume y * κ v y U := by
  have h := ae_all_iff.mpr fun F => one ac same (patch_open F).isClosed_compl
  filter_upwards [h,Measure.rnDeriv_lt_top (sigma v) volume] with y good f _ cu
  exact extend v y (ENNReal.mul_ne_top (Envelope.finite v) f.ne) good cu

theorem total (ac : sigma v ≪ volume)
    (same : ∀ k, intensity (v * spin k) = intensity v) :
    ∀ᵐ y ∂volume, high v y univ = intensity v * (sigma v).rnDeriv volume y := by
  have h := one ac same isClosed_univ
  simp only [measure_univ,mul_one] at h
  have m := Measure.measurable_rnDeriv (sigma v) volume
  refine ae_eq_of_ae_le_of_lintegral_le h (Envelope.finite v)
    (measurable_const.mul m).aemeasurable ?_
  rw [lintegral_const_mul _ m,Measure.lintegral_rnDeriv ac,measure_univ,mul_one]
  exact le_rfl

end SliceOscillations.WindowDensity
