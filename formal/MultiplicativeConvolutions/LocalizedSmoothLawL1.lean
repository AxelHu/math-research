import MultiplicativeConvolutions.SmoothLawEnergy
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The L1 contributions on and off one output cylinder's enlarged
ball. The inside uses the volume of that single ball; the outside
only sees the kernel tail. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalizedSmoothLawL1
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.SmoothLawEnergy
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smoothLaw_pointwise_lintegral (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfc : Continuous f) {K : ℝ} (hK : ∀ x,‖f x‖≤K) (x : V) :
    ENNReal.ofReal ‖smoothLaw μ f x‖ ≤ ∫⁻ y,ENNReal.ofReal ‖f (x-y)‖ ∂μ := by
  have hi : Integrable (fun y=>f (x-y)) μ :=
    Integrable.of_bound (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable K
      (Eventually.of_forall (fun y=>hK (x-y)))
  rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall (fun _=>norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

theorem smoothLaw_off_set (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfc : Continuous f) {K : ℝ} (hK : ∀ x,‖f x‖≤K) {S T A : Set V}
    (hT : MeasurableSet T) (hA : MeasurableSet A)
    (hS : ∀ᵐ y ∂μ,y∈S) (hE : ∀ x∈T,∀ y∈S,x-y∈A) :
    (∫⁻ x in T,ENNReal.ofReal ‖smoothLaw μ f x‖)≤
      μ univ*(∫⁻ z in A,ENNReal.ofReal ‖f z‖) := by
  let F (z : V) := ENNReal.ofReal ‖f z‖
  let G := A.indicator F
  have hM : Measurable (fun p : V×V=>F (p.1-p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (hfc.comp (continuous_fst.sub continuous_snd)).norm.measurable
  calc
    _ ≤ ∫⁻ x in T,∫⁻ y,F (x-y) ∂μ := lintegral_mono (smoothLaw_pointwise_lintegral μ hfc hK)
    _ = ∫⁻ y,∫⁻ x in T,F (x-y) ∂volume ∂μ := lintegral_lintegral_swap hM.aemeasurable
    _ ≤ ∫⁻ y,∫⁻ x,G (x-y) ∂volume ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hS] with y hy
      refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
      filter_upwards [ae_restrict_mem (μ:=volume) hT] with x hx
      change F (x-y)≤A.indicator F (x-y)
      rw [Set.indicator_of_mem (hE x hx y hy)]
    _ = _ := by
      simp_rw [lintegral_sub_right_eq_self G]
      change (∫⁻ _ : V,(∫⁻ x,A.indicator F x) ∂μ) = _
      rw [lintegral_indicator hA,lintegral_const,mul_comm]

theorem smoothLaw_ball_tail (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfc : Continuous f) {K : ℝ} (hK : ∀ x,‖f x‖≤K) (c : V) (b ρ : ℝ)
    (hS : ∀ᵐ y ∂μ,y∈closedBall c b) :
    (∫⁻ x in (closedBall c (b+ρ))ᶜ,ENNReal.ofReal ‖smoothLaw μ f x‖)≤
      μ univ*(∫⁻ z in (ball (0:V) ρ)ᶜ,ENNReal.ofReal ‖f z‖) :=
  smoothLaw_off_set μ hfc hK isClosed_closedBall.measurableSet.compl isOpen_ball.measurableSet.compl
    hS (fun x hx y hy=>by
      rw [Set.mem_compl_iff,mem_closedBall,not_le] at hx
      rw [mem_closedBall] at hy
      rw [Set.mem_compl_iff,mem_ball,dist_zero_right,←dist_eq_norm,not_lt]
      linarith [dist_triangle x y c])

theorem local_l1_small_volume {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) {g : X→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in S,g x ∂μ) ≤ (∫⁻ x in S,g x^2 ∂μ)^(1/2:ℝ)*(μ S)^(1/2:ℝ) := by
  have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  simpa only [Pi.mul_def,mul_one,ENNReal.rpow_two,one_pow,lintegral_const,
    Measure.restrict_apply_univ,one_mul] using
    (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hp hg.aemeasurable
      (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable)

end MultiplicativeConvolutions.LocalizedSmoothLawL1
