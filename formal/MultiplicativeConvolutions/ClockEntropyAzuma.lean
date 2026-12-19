import Mathlib.Probability.Moments.SubGaussian

/-! Bounded conditional Hoeffding and the Azuma step for the calendar
entropy argument. The proof conditions using the actual regular
conditional law rather than assuming a conditional MGF inequality. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockEntropyAzuma
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_conditional_hoeffding (hm : m≤mΩ) {X : Ω→ℝ} {a b : ℝ}
    (hX : Measurable X) (hB : ∀ᵐ x ∂μ,X x∈Icc a b)
    (h0 : μ[X | m]=ᵐ[μ] (fun _=>0)) :
    HasCondSubgaussianMGF m hm X ((‖b-a‖₊/2)^2) μ := by
  have hI : Integrable X μ := Integrable.of_mem_Icc a b hX.aemeasurable hB
  have hkt : condExpKernel μ m ∘ₘ μ.trim hm=μ := condExpKernel_comp_trim hm
  have hBB : ∀ᵐ p ∂μ.trim hm,∀ᵐ x ∂condExpKernel μ m p,X x∈Icc a b := by
    apply Measure.ae_ae_of_ae_comp
    rwa [hkt]
  have hZ : μ[X | m]=ᵐ[μ.trim hm] (fun _=>0) :=
    (stronglyMeasurable_condExp).ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_const h0
  have hC : (fun p=>∫ x,X x ∂condExpKernel μ m p)=ᵐ[μ.trim hm] (fun _=>0) :=
    (condExp_ae_eq_trim_integral_condExpKernel hm hI).symm.trans hZ
  constructor
  · intro t
    rw [hkt]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hB
  · filter_upwards [hBB,hC] with p hp hz t
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hp hz).mgf_le t

theorem actual_bounded_increments_azuma {Y : ℕ→Ω→ℝ} {ℱ : Filtration ℕ mΩ} {B : ℝ≥0}
    (hAd : StronglyAdapted ℱ Y) (hBound : ∀ i,∀ᵐ x ∂μ,Y i x∈Icc (-(B:ℝ)) B)
    (h0 : (∫ x,Y 0 x ∂μ)=0)
    (hZero : ∀ i,μ[Y (i+1) | ℱ i]=ᵐ[μ] (fun _=>0))
    (n : ℕ) {ε : ℝ} (hε : 0≤ε) :
    μ.real {x | ε≤∑ i∈Finset.range n,Y i x} ≤
      Real.exp (-ε^2/(2*n*(B:ℝ)^2)) := by
  have hy (i : ℕ) : Measurable (Y i) := ((hAd i).mono (ℱ.le i)).measurable
  have hc : (‖(B:ℝ)-(-(B:ℝ))‖₊/2 : ℝ≥0)=B := by
    apply NNReal.eq
    change ‖(B:ℝ)-(-(B:ℝ))‖/2=(B:ℝ)
    rw [sub_neg_eq_add,Real.norm_of_nonneg (by positivity)]
    ring
  have hG0 : HasSubgaussianMGF (Y 0) (B^2) μ := by
    simpa only [hc] using
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hy 0).aemeasurable (hBound 0) h0
  have hG (i : ℕ) : HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (B^2) μ := by
    simpa only [hc] using bounded_conditional_hoeffding (ℱ.le i) (hy (i+1)) (hBound (i+1)) (hZero i)
  have H := measure_sum_ge_le_of_hasCondSubgaussianMGF (μ:=μ) (cY:=fun _=>B^2) hAd hG0 n (fun i _=>hG i) hε
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,
    NNReal.coe_pow,←mul_assoc] at H
  exact H

end MultiplicativeConvolutions.ClockEntropyAzuma
