import PeakFlat.DiscretePrefixIntegral
import PeakFlat.PolynomialBarrierTails
import Mathlib.Tactic

/-! Positive finite-array transition with its exact product prefix weights
and the same translation law as the subgaussian estimates. -/
noncomputable section
namespace PeakFlat.FiniteShiftKernel
open MeasureTheory Measure Set Finset PolynomialBarrierTails DiscretePrefixIntegral StoppedShiftLaw
open scoped ENNReal

variable {A W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {I : Type*} [Fintype I] {J : A→I→Type*} [∀ a i,Fintype (J a i)]
  [∀ a i,MeasurableSpace (J a i)] [∀ a i,MeasurableSingletonClass (J a i)]
local instance : DecidableEq I := Classical.decEq I

def shiftLaw (p : ∀ a i,J a i→ℝ≥0∞) (O : ∀ a,(∀ i,J a i)→W) (a : A) : Measure W :=
  (Measure.pi (fun i=>indexLaw (p a i))).map (O a)

def kernel (p : ∀ a i,J a i→ℝ≥0∞) (K : ∀ a,(∀ i,J a i)→A)
    (O : ∀ a,(∀ i,J a i)→W) (ρ : ℝ) (d : ℕ) :
    ((A×W)→ℝ)→ₗ[ℝ] ((A×W)→ℝ) where
  toFun F z := (ρ^d)⁻¹*∑ f : (∀ i,J z.1 i),
    (∏ i,(p z.1 i (f i)).toReal)*F (K z.1 f,ρ⁻¹ • (z.2-O z.1 f))
  map_add' F G := by
    funext z
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    ring

omit [MeasurableSpace W] [BorelSpace W] [∀ a i,MeasurableSpace (J a i)] [∀ a i,MeasurableSingletonClass (J a i)] in
theorem kernel_apply (p : ∀ a i,J a i→ℝ≥0∞) (K : ∀ a,(∀ i,J a i)→A)
    (O : ∀ a,(∀ i,J a i)→W) (ρ : ℝ) (d : ℕ) (F : (A×W)→ℝ) (a : A) (y : W) :
    kernel p K O ρ d F (a,y) = (ρ^d)⁻¹*(∑ f : (∀ i,J a i),
      (∏ i,(p a i (f i)).toReal)*F (K a f,ρ⁻¹ • (y-O a f))) := rfl

omit [MeasurableSpace W] [BorelSpace W] [∀ a i,MeasurableSpace (J a i)] [∀ a i,MeasurableSingletonClass (J a i)] in
theorem kernel_mono (p : ∀ a i,J a i→ℝ≥0∞) (K : ∀ a,(∀ i,J a i)→A)
    (O : ∀ a,(∀ i,J a i)→W) {ρ : ℝ} (hρ : 0≤ρ) (d : ℕ) :
    Monotone (kernel p K O ρ d) := by
  intro F G h z
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun f _=>mul_le_mul_of_nonneg_left (h _) (Finset.prod_nonneg fun _ _=>ENNReal.toReal_nonneg))
    (inv_nonneg.mpr (pow_nonneg hρ _))

theorem kernel_of_spatial_function (p : ∀ a i,J a i→ℝ≥0∞)
    (hn : ∀ a i,∑ j,p a i j=1)
    (K : ∀ a,(∀ i,J a i)→A) (O : ∀ a,(∀ i,J a i)→W)
    (ρ : ℝ) (d : ℕ) (F : W→ℝ) (hF : Measurable F) (a : A) (y : W) :
    kernel p K O ρ d (fun z=>F z.2) (a,y) =
      (ρ^d)⁻¹*(∫ w,F (ρ⁻¹ • (y-w)) ∂shiftLaw p O a) := by
  unfold shiftLaw
  have hh : Measurable (fun w : W=>F (ρ⁻¹ • (y-w))) := hF.comp (by fun_prop)
  rw [integral_map (measurable_of_countable _).aemeasurable hh.aestronglyMeasurable,
    indexLaw_pi_integral (p a) (hn a)]
  rfl

theorem kernel_weight_bounds (p : ∀ a i,J a i→ℝ≥0∞)
    (hn : ∀ a i,∑ j,p a i j=1)
    (K : ∀ a,(∀ i,J a i)→A) (O : ∀ a,(∀ i,J a i)→W)
    (k d : ℕ) {ρ C c : ℝ} (hρ : 0<ρ) (hC : 0≤C) (hc : 0<c)
    (hsmall : (ρ^d)⁻¹*(4*ρ)^k≤1/8)
    (hTail : ∀ a t,0≤t → (shiftLaw p O a).real {z : W | t≤‖z‖} ≤ C*Real.exp (-c*t^2)) :
    ∃ R≥1,∃ B>0,∀ a y,
      (kernel p K O ρ d (fun z=>weight k z.2) (a,y) ≤ B*weight k y) ∧
      (R<‖y‖ → kernel p K O ρ d (fun z=>weight k z.2) (a,y) ≤ weight k y/4) := by
  letI (a : A) (i : I) : IsProbabilityMeasure (indexLaw (p a i)) :=
    indexLaw_probability _ (hn a i)
  letI (a : A) : IsProbabilityMeasure (shiftLaw p O a) :=
    isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  obtain ⟨R,hR,B,hB,H⟩ := uniform_barrier_for_gaussian_shifts (shiftLaw p O) k d hρ hC hc hsmall hTail
  exact ⟨R,hR,B,hB,fun a y=>by
    rw [kernel_of_spatial_function p hn K O ρ d _ (weight_continuous k).measurable]
    exact H a y⟩

#print axioms kernel_mono
#print axioms kernel_weight_bounds
end PeakFlat.FiniteShiftKernel
