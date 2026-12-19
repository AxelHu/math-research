import MultiplicativeConvolutions.DyadicAbsoluteContinuity

/-! Assemble the actual cutoff, true dyadic convolution differences,
and weak convergence into the L1-band absolute-continuity criterion. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicRealTests
open MultiplicativeConvolutions.DyadicAbsoluteContinuity
open Set Filter MeasureTheory Topology Complex
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.ScaledBandTaylor
open MultiplicativeConvolutions.DyadicSchwartzCutoff
open MultiplicativeConvolutions.DyadicWeakApprox

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]


theorem real_test (μ : Measure V) [IsFiniteMeasure μ] (g : V→ℝ) (hg : Continuous g) (hg1 : ∀ x,‖g x‖≤1) :
    Tendsto (fun n=>∫ x,g x*(dyadicSmooth μ n x).re) atTop (𝓝 (∫ x,g x ∂μ)) := by
  let f (n : ℕ) (x : V) := (dyadicSmooth μ n x).re
  let z (x : V) : ℂ := g x
  have hz : Continuous z := Complex.continuous_ofReal.comp hg
  have hz1 (x : V) : ‖z x‖≤1 := by simpa only [z,Complex.norm_real] using hg1 x
  have H := tendsto_dyadic_weak μ hz hz1
  have Hi (n : ℕ) : Integrable (fun x=>z x*dyadicSmooth μ n x) :=
    (dyadicSmooth_integrable μ n).bdd_mul hz.aestronglyMeasurable (Eventually.of_forall hz1)
  have Hz : Integrable z μ := Integrable.of_bound hz.aestronglyMeasurable 1 (Eventually.of_forall hz1)
  have HA (n : ℕ) : (∫ x,z x*dyadicSmooth μ n x).re=(∫ x,g x*f n x) := by
    have Hn := integral_re (Hi n)
    change (∫ x,(z x*dyadicSmooth μ n x).re)=(∫ x,z x*dyadicSmooth μ n x).re at Hn
    refine Hn.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,f]
  have HB : (∫ x,z x ∂μ).re=(∫ x,g x ∂μ) := by
    have Hμ := integral_re Hz
    change (∫ x,(z x).re ∂μ)=(∫ x,z x ∂μ).re at Hμ
    simpa only [z,Complex.ofReal_re] using Hμ.symm
  have H' := Complex.continuous_re.continuousAt.tendsto.comp H
  change Tendsto (fun n=>(∫ x,z x*dyadicSmooth μ n x).re) atTop (𝓝 (∫ x,z x ∂μ).re) at H'
  simpa only [HA,HB] using H'

theorem bounded_real_test (μ : Measure V) [IsFiniteMeasure μ] (g : V→ℝ) (hg : Continuous g)
    {B : ℝ} (hb : ∀ x,‖g x‖≤B) :
    Tendsto (fun n=>∫ x,g x*(dyadicSmooth μ n x).re) atTop (𝓝 (∫ x,g x ∂μ)) := by
  let C:=max 1 B
  have hC : 0<C:=zero_lt_one.trans_le (le_max_left _ _)
  let w (x : V):=C⁻¹*g x
  have hw (x : V) : ‖w x‖≤1 := by
    rw [show w x=C⁻¹*g x from rfl,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC),←div_eq_inv_mul]
    exact (div_le_one hC).mpr ((hb x).trans (le_max_right _ _))
  have h := (real_test μ w (continuous_const.mul hg) hw).const_mul C
  have H (x : V) : C*w x=g x := by dsimp [w];rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
  have H₁ (n : ℕ) : C*(∫ x,w x*(dyadicSmooth μ n x).re)=∫ x,g x*(dyadicSmooth μ n x).re := by
    rw [←integral_const_mul];simp only [←mul_assoc,H]
  have H₂ : C*(∫ x,w x ∂μ)=∫ x,g x ∂μ := by rw [←integral_const_mul];simp only [H]
  simpa only [H₁,H₂] using h
end MultiplicativeConvolutions.DyadicRealTests
