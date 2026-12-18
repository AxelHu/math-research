import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A bounded real observable can be averaged through a probability
kernel. This transfers the stationarity identity on measures to
signed Bochner expectations without any assumption of pointwise
continuity of the stopped kernel. -/
noncomputable section
namespace ConditionalPowers.ClockBindIntegral
open MeasureTheory Measure Set Filter
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem integral_bind_nonneg_bounded
    (m : Measure X) (K : X→Measure Y) [∀ x,IsProbabilityMeasure (K x)] (hK : AEMeasurable K m)
    (f : Y→ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ y,f y≤C) (hPos : ∀ y,0≤f y) :
    (∫ y,f y ∂m.bind K)=∫ x,(∫ y,f y ∂K x) ∂m := by
  let F (y : Y) := ENNReal.ofReal (f y)
  let G (x : X) := ∫⁻ y,F y ∂K x
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hG : AEMeasurable G m := (Measure.measurable_lintegral hF).comp_aemeasurable hK
  have hFin (x : X) : G x ≠ ∞ := by
    have H : G x≤ENNReal.ofReal C := calc
      _ ≤ ∫⁻ _ : Y,ENNReal.ofReal C ∂K x := lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hC y))
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
    exact (H.trans_lt ENNReal.ofReal_lt_top).ne
  have e (x : X) : (∫ y,f y ∂K x)= (G x).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hPos) hf.aestronglyMeasurable
  simp_rw [e]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>ENNReal.toReal_nonneg)
    ((ENNReal.measurable_toReal.comp_aemeasurable hG).aestronglyMeasurable)]
  simp_rw [ENNReal.ofReal_toReal (hFin _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hPos) hf.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (Measure.lintegral_bind hK hF.aemeasurable)

theorem integral_bind_bounded
    (m : Measure X) [IsProbabilityMeasure m] (K : X→Measure Y)
    [∀ x,IsProbabilityMeasure (K x)] (hK : AEMeasurable K m)
    (f : Y→ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ y,‖f y‖≤C) :
    (∫ y,f y ∂m.bind K)=∫ x,(∫ y,f y ∂K x) ∂m := by
  letI : IsProbabilityMeasure (m.bind K) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK]
    simp only [measure_univ,lintegral_one]⟩
  let g (y : Y) := f y+C
  have hg : Measurable g := hf.add measurable_const
  have hPos (y : Y) : 0≤g y := by have h := (abs_le.mp (hC y)).1; dsimp only [g]; linarith
  have hUp (y : Y) : g y≤2*C := by have h := (abs_le.mp (hC y)).2; dsimp only [g]; linarith
  have H := integral_bind_nonneg_bounded m K hK g hg hUp hPos
  have hInt (ν : Measure Y) [IsFiniteMeasure ν] : Integrable f ν :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have hEq (x : X) : (∫ y,g y ∂K x)=(∫ y,f y ∂K x)+C := by
    rw [show g=fun y=>f y+C from rfl,integral_add (hInt _) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  have hEqOuter : AEStronglyMeasurable (fun x=>∫ y,f y ∂K x) m := by
    let Φ (y : Y) := ENNReal.ofReal (g y)
    have hΦ : Measurable Φ := ENNReal.measurable_ofReal.comp hg
    have e (x : X) : (∫ y,f y ∂K x)=(∫⁻ y,Φ y ∂K x).toReal-C := by
      have eG : (∫ y,g y ∂K x)=(∫⁻ y,Φ y ∂K x).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hPos) hg.aestronglyMeasurable
      linarith only [eG,hEq x]
    simp_rw [e]
    exact ((ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_lintegral hΦ).comp_aemeasurable hK)).sub aemeasurable_const).aestronglyMeasurable
  have hInner (x : X) : ‖∫ y,f y ∂K x‖≤C := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=K x) (f:=f) (C:=C) (ae_of_all _ hC)
  have hi : Integrable (fun x=>∫ y,f y ∂K x) m :=
    (integrable_const C).mono' hEqOuter (ae_of_all _ hInner)
  simp_rw [hEq] at H
  rw [show g=fun y=>f y+C from rfl,integral_add (hInt _) (integrable_const _),
    integral_add hi (integrable_const _)] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  exact add_right_cancel H

#print axioms integral_bind_nonneg_bounded
#print axioms integral_bind_bounded
end ConditionalPowers.ClockBindIntegral
