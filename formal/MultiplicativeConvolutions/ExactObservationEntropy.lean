import MultiplicativeConvolutions.DyadicObservationFiltration
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Entropy of a finite label under an arbitrary observation σ-algebra.
The dyadic grid entropies converge to the entropy under the exact
observation. Conditional Jensen gives information monotonicity. -/
noncomputable section
namespace MultiplicativeConvolutions.ExactObservationEntropy

open Filter Set MeasureTheory Topology
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.DyadicObservationFiltration

variable {X A I : Type*} [mX : MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]

def eventIndicator (W : X→A) (a : A) : X→ℝ := (W ⁻¹' {a}).indicator (fun _=>1)

def probGiven (M : MeasurableSpace X) (W : X→A) (a : A) : X→ℝ :=
  @MeasureTheory.condExp X ℝ M mX _ _ _ Q (eventIndicator W a)

def labelEntropy [Fintype A] (M : MeasurableSpace X) (W : X→A) : ℝ :=
  ∑ a,@MeasureTheory.integral X ℝ _ _ mX Q (fun x=>Real.negMulLog (probGiven (mX:=mX) Q M W a x))

def labelInformation [Fintype A] (M : MeasurableSpace X) (W : X→A) : ℝ :=
  labelEntropy (mX:=mX) Q ⊥ W-labelEntropy (mX:=mX) Q M W

omit mX [IsProbabilityMeasure Q] in
theorem indicator_mem (W : X→A) (a : A) (x : X) : eventIndicator W a x∈Icc (0:ℝ) 1 := by
  unfold eventIndicator
  by_cases h : x∈W ⁻¹' {a} <;> simp [h]

theorem indicator_integrable [MeasurableSpace A] [MeasurableSingletonClass A] (W : X→A)
    (hW : Measurable[mX] W) (a : A) : Integrable (eventIndicator W a) Q :=
  (integrable_const (1:ℝ)).indicator (hW (measurableSet_singleton a))

theorem probGiven_mem [MeasurableSpace A] [MeasurableSingletonClass A] {M : MeasurableSpace X}
    (hM : M ≤ mX) (W : X→A) (hW : Measurable[mX] W) (a : A) :
    ∀ᵐ x ∂Q,probGiven (mX:=mX) Q M W a x∈Icc (0:ℝ) 1 := by
  letI : MeasurableSpace X := mX
  have h0 : 0 ≤ᵐ[Q] probGiven (mX:=mX) Q M W a :=
    condExp_nonneg (Eventually.of_forall (fun x=>(indicator_mem W a x).1))
  have h1 : probGiven (mX:=mX) Q M W a ≤ᵐ[Q] Q[(fun _=>1)|M] :=
    condExp_mono (indicator_integrable Q W hW a) (integrable_const 1)
      (Eventually.of_forall (fun x=>(indicator_mem W a x).2))
  rw [condExp_const hM] at h1
  filter_upwards [h0,h1] with x hx hy
  exact ⟨hx,hy⟩

theorem negMulLog_bounded : ∃ C : ℝ,∀ z∈Icc (0:ℝ) 1,‖Real.negMulLog z‖≤C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image Real.continuous_negMulLog.norm.continuousOn
  exact ⟨C,fun z hz=>hC (mem_image_of_mem _ hz)⟩

omit [IsProbabilityMeasure Q] in
theorem probGiven_measurable {M : MeasurableSpace X} (hM : M ≤ mX) (W : X→A) (a : A) :
    Measurable[mX] (probGiven (mX:=mX) Q M W a) :=
  (stronglyMeasurable_condExp (μ:=Q) (f:=eventIndicator W a)).measurable.mono hM le_rfl

theorem negMulLog_probGiven_integrable [MeasurableSpace A] [MeasurableSingletonClass A]
    {M : MeasurableSpace X} (hM : M ≤ mX) (W : X→A) (hW : Measurable[mX] W) (a : A) :
    Integrable (Real.negMulLog ∘ probGiven (mX:=mX) Q M W a) Q := by
  letI : MeasurableSpace X := mX
  obtain ⟨C,hC⟩ := negMulLog_bounded
  exact Integrable.of_bound
    (Real.continuous_negMulLog.measurable.comp (probGiven_measurable (mX:=mX) Q hM W a)).aestronglyMeasurable C
    ((probGiven_mem (mX:=mX) Q hM W hW a).mono (fun _ hx=>hC _ hx))

theorem labelEntropy_antitone [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N : MeasurableSpace X} (hMN : M ≤ N) (hN : N ≤ mX) (W : X→A) (hW : Measurable[mX] W) :
    labelEntropy (mX:=mX) Q N W≤labelEntropy (mX:=mX) Q M W := by
  letI : MeasurableSpace X := mX
  have hM := hMN.trans hN
  apply Finset.sum_le_sum
  intro a _
  let f := probGiven (mX:=mX) Q N W a
  have hJ := Real.concaveOn_negMulLog.condExp_map_le (μ:=Q) hM
    (Real.continuous_negMulLog.upperSemicontinuous.upperSemicontinuousOn (Ici 0))
    ((probGiven_mem (mX:=mX) Q hN W hW a).mono (fun _ hx=>hx.1)) isClosed_Ici
    (integrable_condExp (μ:=Q) (m:=N) (f:=eventIndicator W a))
    (negMulLog_probGiven_integrable (mX:=mX) Q hN W hW a)
  have hTower : Q[f|M]=ᵐ[Q] probGiven (mX:=mX) Q M W a := condExp_condExp_of_le hMN hN
  have hAE : (fun x=>Q[Real.negMulLog ∘ f|M] x) ≤ᵐ[Q]
      (fun x=>Real.negMulLog (probGiven (mX:=mX) Q M W a x)) := by
    filter_upwards [hJ,hTower] with x hx ht
    exact hx.trans_eq (congrArg Real.negMulLog ht)
  calc
    _ = ∫ x,Q[Real.negMulLog ∘ f|M] x ∂Q := (integral_condExp hM).symm
    _ ≤ _ := integral_mono_ae integrable_condExp (negMulLog_probGiven_integrable (mX:=mX) Q hM W hW a) hAE

theorem labelInformation_nonneg [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M : MeasurableSpace X} (hM : M ≤ mX) (W : X→A) (hW : Measurable[mX] W) :
    0≤labelInformation (mX:=mX) Q M W :=
  sub_nonneg.mpr (labelEntropy_antitone (mX:=mX) Q bot_le hM W hW)

theorem labelInformation_mono [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N : MeasurableSpace X} (hMN : M ≤ N) (hN : N ≤ mX) (W : X→A) (hW : Measurable[mX] W) :
    labelInformation (mX:=mX) Q M W≤labelInformation (mX:=mX) Q N W :=
  sub_le_sub_left (labelEntropy_antitone (mX:=mX) Q hMN hN W hW) _

theorem filtration_labelEntropy_tendsto [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (F : Filtration ℕ mX) (W : X→A) (hW : Measurable W) :
    Tendsto (fun n=>labelEntropy (mX:=mX) Q (F n) W) atTop
      (𝓝 (labelEntropy (mX:=mX) Q (⨆ n,F n) W)) := by
  obtain ⟨C,hC⟩ := negMulLog_bounded
  unfold labelEntropy
  apply tendsto_finset_sum
  intro a _
  apply tendsto_integral_of_dominated_convergence (fun _=>C)
  · intro n
    exact (Real.continuous_negMulLog.measurable.comp (probGiven_measurable (mX:=mX) Q
      (F.le n) W a)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact (probGiven_mem (mX:=mX) Q (F.le n) W hW a).mono (fun _ hx=>hC _ hx)
  · filter_upwards [MeasureTheory.tendsto_ae_condExp (ℱ:=F) (μ:=Q) (eventIndicator W a)] with x hx
    exact (Real.continuous_negMulLog.continuousAt.tendsto.comp hx)

theorem dyadic_labelEntropy_tendsto [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (U : X→I→ℝ) (hU : Measurable U) (W : X→A) (hW : Measurable W) :
    Tendsto (fun n=>labelEntropy (mX:=mX) Q (gridSigma U n) W) atTop
      (𝓝 (labelEntropy (mX:=mX) Q (MeasurableSpace.comap U inferInstance) W)) := by
  rw [←gridSigma_sup U]
  exact filtration_labelEntropy_tendsto Q (filtration U hU) W hW

theorem dyadic_labelInformation_tendsto [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (U : X→I→ℝ) (hU : Measurable U) (W : X→A) (hW : Measurable[mX] W) :
    Tendsto (fun n=>labelInformation (mX:=mX) Q (gridSigma U n) W) atTop
      (𝓝 (labelInformation (mX:=mX) Q (MeasurableSpace.comap U inferInstance) W)) := by
  exact tendsto_const_nhds.sub (dyadic_labelEntropy_tendsto (mX:=mX) Q U hU W hW)

end MultiplicativeConvolutions.ExactObservationEntropy
