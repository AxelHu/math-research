import PeakFlat.PositiveBlockTests
import PeakFlat.EntropyCellCounting

/-! A negative linear phase test detects the bad tail without an
exponential-integrand approximation. Both tests are signed Fourier
polynomials, as needed for the actual finite clock transfer. -/
noncomputable section
namespace PeakFlat.PhaseTestTail
open Real Set Finset MeasureTheory
open PeakFlat.PositiveBlockTests
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def phaseTest (y : Fin n→X→ℝ) (α : ℝ) (x : X) : ℝ :=
  ∏ j,(1+α*y j x)

omit [MeasurableSpace X] in
theorem phaseTest_pos (y : Fin n→X→ℝ) (hy : ∀ j x,|y j x|≤1) {α : ℝ}
    (hα : |α|≤1/2) (x : X) : 0<phaseTest y α x := by
  apply Finset.prod_pos
  intro j _
  have H : |α*y j x|≤1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hy j x) (abs_nonneg α)).trans (by simpa only [mul_one] using hα)
  have H' := (abs_le.mp H).1
  linarith only [H']

theorem phaseTest_integrable (μ : Measure X) [IsFiniteMeasure μ] (y : Fin n→X→ℝ)
    (hy : ∀ j x,|y j x|≤1) (hm : ∀ j,Measurable (y j)) {α : ℝ} (hα : |α|≤1/2) :
    Integrable (phaseTest y α) μ := by
  have hMeas : Measurable (phaseTest y α) :=
    Finset.measurable_prod _ (fun j _=>measurable_const.add (measurable_const.mul (hm j)))
  refine Integrable.of_mem_Icc 0 (2^n) hMeas.aemeasurable (ae_of_all _ (fun x=>⟨(phaseTest_pos y hy hα x).le,?_⟩))
  have H (j : Fin n) : 0≤1+α*y j x ∧ 1+α*y j x≤2 := by
    have H : |α*y j x|≤1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hy j x) (abs_nonneg α)).trans (by simpa only [mul_one] using hα)
    have H' := abs_le.mp H
    constructor <;> linarith only [H'.1,H'.2]
  have HH := Finset.prod_le_prod (s:=(Finset.univ : Finset (Fin n))) (fun j _=>(H j).1) (fun j _=>(H j).2)
  simpa only [phaseTest,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using HH

omit [MeasurableSpace X] in
theorem test_large_on_good (y : Fin n→X→ℝ) (hy : ∀ j x,|y j x|≤1)
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1) (x : X) (hGood : (n:ℝ)*b/4≤∑ j,y j x) :
    Real.exp ((n:ℝ)*b^2/64)≤phaseTest y (b/8) x := by
  have hα : |b/8|≤1/2 := by rw [abs_of_nonneg (by positivity)]; linarith only [hb₁]
  have H := log_linear_product_lower (fun j=>y j x) (fun j=>hy j x) hα
  have T := mul_le_mul_of_nonneg_left hGood (show 0≤b/8 by positivity)
  have H' : (n:ℝ)*b^2/64≤Real.log (phaseTest y (b/8) x) := by
    change _≤Real.log (∏ j,(1+b/8*y j x))
    nlinarith only [H,T]
  rw [←Real.exp_log (phaseTest_pos y hy hα x)]
  exact Real.exp_le_exp.mpr H'

omit [MeasurableSpace X] in
theorem test_large_on_bad (y : Fin n→X→ℝ) (hy : ∀ j x,|y j x|≤1)
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1) (x : X) (hBad : (∑ j,y j x)≤(n:ℝ)*b/4) :
    Real.exp (-3*(n:ℝ)*b^2/64)≤phaseTest y (-b/8) x := by
  have hα : |-b/8|≤1/2 := by rw [abs_of_nonpos (by linarith only [hb])]; linarith only [hb₁]
  have H := log_linear_product_lower (fun j=>y j x) (fun j=>hy j x) hα
  have T := mul_le_mul_of_nonpos_left hBad (show -b/8≤0 by linarith only [hb])
  have H' : -3*(n:ℝ)*b^2/64≤Real.log (phaseTest y (-b/8) x) := by
    change _≤Real.log (∏ j,(1+(-b/8)*y j x))
    nlinarith only [H,T]
  rw [←Real.exp_log (phaseTest_pos y hy hα x)]
  exact Real.exp_le_exp.mpr H'

theorem true_phase_bad_mass (μ : Measure X) [IsProbabilityMeasure μ]
    (y : Fin n→X→ℝ) (hy : ∀ j x,|y j x|≤1) (hm : ∀ j,Measurable (y j))
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1)
    (hMoment : (∫ x,phaseTest y (-b/8) x ∂μ)≤(1-b^2/16)^n) :
    μ.real {x | (∑ j,y j x)<(n:ℝ)*b/4}≤Real.exp (-(n:ℝ)*b^2/64) := by
  let D : Set X := {x | (∑ j,y j x)<(n:ℝ)*b/4}
  have hD : MeasurableSet D :=
    measurableSet_lt (Finset.measurable_sum _ (fun j _=>hm j)) measurable_const
  have hα : |-b/8|≤1/2 := by rw [abs_of_nonpos (by linarith only [hb])]; linarith only [hb₁]
  let F := phaseTest y (-b/8)
  have hI : Integrable F μ := phaseTest_integrable μ y hy hm hα
  let A := Real.exp (-3*(n:ℝ)*b^2/64)
  have hA : 0<A := Real.exp_pos _
  have HH : (∫ _ in D,A ∂μ)≤∫ x in D,F x ∂μ :=
    setIntegral_mono_on (integrable_const _) hI.integrableOn hD
      (fun x hx=>test_large_on_bad y hy hb hb₁ x (le_of_lt hx))
  rw [setIntegral_const,smul_eq_mul] at HH
  have H := (HH.trans (setIntegral_le_integral hI (ae_of_all _ (fun x=>(phaseTest_pos y hy hα x).le)))).trans hMoment
  have hQ : 0≤1-b^2/16 := by nlinarith only [hb,hb₁,mul_nonneg hb (sub_nonneg.mpr hb₁)]
  have hExp : (1-b^2/16)^n≤Real.exp (-(n:ℝ)*b^2/16) := by
    have hMinor : 1-b^2/16≤Real.exp (-(b^2/16)) := by
      linarith only [Real.add_one_le_exp (-(b^2/16))]
    have h := pow_le_pow_left₀ hQ hMinor n
    rw [←Real.exp_nat_mul] at h
    convert h using 2; ring
  have H' := (le_div_iff₀ hA).mpr (H.trans hExp)
  unfold D A at H'
  rw [←Real.exp_sub] at H'
  convert H' using 2; ring

#print axioms test_large_on_good
#print axioms true_phase_bad_mass
end PeakFlat.PhaseTestTail
