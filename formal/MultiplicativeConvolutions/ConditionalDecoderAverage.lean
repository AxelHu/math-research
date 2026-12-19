import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real

/-! Averaging independent states and incidence parameters. An exceptional set
is needed separately at each state; no jointly measurable choice of these
sets is assumed or used. -/
noncomputable section
namespace MultiplicativeConvolutions.ConditionalDecoderAverage
open Set MeasureTheory Filter
open scoped Classical ENNReal
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

def condition (μ : Measure Z) (T : Set Z) : Measure Z := (μ T)⁻¹ • μ.restrict T

theorem condition_probability (μ : Measure Z) [IsFiniteMeasure μ] (T : Set Z) (hT : 0<μ.real T) :
    IsProbabilityMeasure (condition μ T) := by
  constructor
  have hp : μ T≠0 := fun h=>by simp [Measure.real,h] at hT
  simp [condition,ENNReal.inv_mul_cancel hp (measure_ne_top μ T)]

theorem ae_condition_mem (μ : Measure Z) (T : Set Z) (hT : MeasurableSet T) :
    ∀ᵐ z ∂condition μ T,z∈T := (Measure.ae_smul_measure (ae_restrict_mem hT) _)

theorem condition_real_le (μ : Measure Z) [IsFiniteMeasure μ] (T S : Set Z) (hS : MeasurableSet S) :
    (condition μ T).real S≤μ.real S/μ.real T := by
  simp only [condition,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,Measure.restrict_apply hS,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono inter_subset_left))
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

theorem average_bad_fibers (Q : Measure X) [IsProbabilityMeasure Q] (η : Measure Z) [IsProbabilityMeasure η]
    (L : X→ℝ) (F : X×Z→ℝ) (hL : Integrable L Q) (hF : Integrable F (Q.prod η))
    (c M ε : ℝ) (hc : 0≤c) (hM : 0≤M) (T : Set Z) (hT : ∀ᵐ z ∂η,z∈T)
    (hgood : ∀ᵐ x ∂Q,L x≤M ∧ (∀ z,0≤F (x,z)) ∧ ∃ S : Set Z,MeasurableSet S ∧ η.real S≤ε ∧
      ∀ z∈T,z∉S→L x≤F (x,z)+c) :
    (∫ x,L x ∂Q)≤(∫ z,∫ x,F (x,z) ∂Q ∂η)+c+M*ε := by
  have fiber : ∀ᵐ x ∂Q,L x≤(∫ z,F (x,z) ∂η)+c+M*ε := by
    filter_upwards [hgood,hF.prod_right_ae] with x hx hi
    obtain ⟨hLM,hFnon,S,hS,hε,h⟩ := hx
    let err := S.indicator (fun _ : Z=>M)
    have hiE : Integrable err η := (integrable_const M).indicator hS
    have hm : ∀ᵐ z ∂η,L x≤F (x,z)+c+err z := hT.mono fun z hz=>by
      by_cases hzs : z∈S
      · dsimp [err];rw [indicator_of_mem hzs];linarith [hFnon z]
      · simpa only [err,indicator_of_notMem hzs,add_zero] using h z hz hzs
    have H := integral_mono_ae (integrable_const _) ((hi.add (integrable_const c)).add hiE) hm
    rw [integral_add' (hi.add (integrable_const c)) hiE,integral_add' hi (integrable_const c)] at H
    have hE : (∫ z,err z ∂η)=M*η.real S := by
      rw [show (∫ z,err z ∂η)=∫ _ in S,M ∂η from integral_indicator hS, setIntegral_const]
      simp [smul_eq_mul,mul_comm]
    simp only [integral_const,probReal_univ,one_smul,hE] at H
    exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε hM))
  have hi := hF.integral_prod_left
  have H := integral_mono_ae hL ((hi.add (integrable_const c)).add (integrable_const (M*ε))) fiber
  rw [integral_add' (hi.add (integrable_const c)) (integrable_const (M*ε)),
    integral_add' hi (integrable_const c),←integral_prod _ hF,integral_prod_symm _ hF] at H
  simpa only [integral_const,probReal_univ,one_smul] using H

end MultiplicativeConvolutions.ConditionalDecoderAverage
