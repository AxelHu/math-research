import ConditionalPowers.GaussianAtomic
import ConditionalPowers.FourierSampling
import ConditionalPowers.UniformScale
import Mathlib.MeasureTheory.Integral.Prod

/-! The smooth Gaussian majorant for an actual finite measure,
with an arbitrary complex multiplier dominated by one. -/
noncomputable section
namespace ConditionalPowers.GaussianLaw

open MeasureTheory Set Metric GaussianPairs GaussianMajorant GaussianAtomic DyadicEnergy
open scoped ENNReal NNReal ComplexConjugate FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def transform (μ : Measure V) (f : V → ℂ) (ξ : V) :=
  ∫ u, f u * wave ξ u ∂μ

theorem weightedVolume_finite {b : ℝ} (hb : 0<b) :
    IsFiniteMeasure (weightedVolume (V:=V) b) := by
  have h : Integrable (fun _ : V => (1:ℂ)) (weightedVolume b) := by
    simpa [wave] using integrable_pair hb (0:V) (0:V)
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℂ) ≠ 0)).mp h

theorem transform_law_measurable (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hf : Measurable f) : StronglyMeasurable (transform μ f) := by
  have hw : Continuous (fun x : V×V => wave x.1 x.2) := by
    unfold wave
    fun_prop
  exact (hf.comp measurable_snd |>.mul hw.measurable).stronglyMeasurable.integral_prod_right'

omit [FiniteDimensional ℝ V] in
theorem transform_integrable (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hf : Measurable f) (hF : ∀ x, ‖f x‖≤1) (ξ : V) :
    Integrable (fun u => f u*wave ξ u) μ := by
  have hw : Continuous (fun u => wave ξ u) := by unfold wave; fun_prop
  exact Integrable.of_bound (hf.mul hw.measurable).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by simpa only [norm_mul,wave_norm,mul_one] using hF u)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem transform_value_bound (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hF : ∀ x, ‖f x‖≤1) (ξ : V) :
    ‖transform μ f ξ‖ ≤ μ.real univ := by
  unfold transform
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : (fun u => ‖f u*wave ξ u‖) ≤ᵐ[μ] (fun _ => (1:ℝ)) :=
    Filter.Eventually.of_forall fun u => by simpa only [norm_mul,wave_norm,mul_one] using hF u
  simpa only [integral_const,smul_eq_mul,mul_one] using integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const (1:ℝ)) h

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem pair_transform_identity (μ : Measure V) (f : V → ℂ) (ξ : V) :
    ((‖transform μ f ξ‖^2 : ℝ):ℂ) =
      ∫ u, ∫ v, (f u*conj (f v))*(wave ξ u*conj (wave ξ v)) ∂μ ∂μ := by
  let q (u : V) := f u*wave ξ u
  have he (u v : V) : ((f u*conj (f v))*(wave ξ u*conj (wave ξ v))) =
      q u * conj (q v) := by simp only [q,map_mul]; ring
  have he' (u : V) : (∫ v, (f u*conj (f v))*(wave ξ u*conj (wave ξ v)) ∂μ) =
      q u * conj (∫ v, q v ∂μ) := by
    simp_rw [he]
    exact (integral_const_mul (μ:=μ) (q u) (fun v => conj (q v))).trans
      (congrArg ((q u)*·) (integral_conj (μ:=μ) (f:=q)))
  simp_rw [he']
  have hq :
      (∫ u, q u * conj (∫ v, q v ∂μ) ∂μ) = (∫ u, q u ∂μ)*conj (∫ v, q v ∂μ) :=
    integral_mul_const (μ:=μ) (conj (∫ v, q v ∂μ)) q
  rw [hq,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

/-- The Gaussian energy estimate holds for the actual measure,
not a discretization of its support. Coincident points and atoms
are allowed just as in the finite source argument. -/
theorem gaussian_weighted_law (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hf : Measurable f) (hF : ∀ x, ‖f x‖≤1)
    {b : ℝ} (hb : 0<b) :
    (∫ ξ, ‖transform μ f ξ‖^2 ∂weightedVolume b) ≤
      ∫ x, ∫ y, kernel b x y ∂μ ∂μ := by
  let Γ := weightedVolume (V:=V) b
  letI : IsFiniteMeasure Γ := weightedVolume_finite hb
  let K (u : V×V) (ξ : V) :=
    (f u.1 * conj (f u.2))*(wave ξ u.1 * conj (wave ξ u.2))
  have hw₁ : Continuous (fun p : (V×V)×V => wave p.2 p.1.1) := by unfold wave; fun_prop
  have hw₂ : Continuous (fun p : (V×V)×V => wave p.2 p.1.2) := by unfold wave; fun_prop
  have hm : Measurable (Function.uncurry K) := by
    exact ((hf.comp measurable_fst.fst).mul
      (Complex.continuous_conj.measurable.comp (hf.comp measurable_fst.snd))).mul
      (hw₁.measurable.mul (Complex.continuous_conj.measurable.comp hw₂.measurable))
  have hK : ∀ z : (V×V)×V, ‖Function.uncurry K z‖≤1 := by
    intro z
    change ‖(f z.1.1 * conj (f z.1.2))*(wave z.2 z.1.1 * conj (wave z.2 z.1.2))‖≤1
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,wave_norm,wave_norm,one_mul,mul_one]
    exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)
  have hi : Integrable (Function.uncurry K) ((μ.prod μ).prod Γ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hK)
  have hswap := hi.swap
  have hswap' : Integrable (fun p : V×(V×V) => K p.2 p.1) (Γ.prod (μ.prod μ)) := hswap
  have hintegral :
      (∫ ξ, (↑(‖transform μ f ξ‖^2) : ℂ) ∂Γ) = ∫ u, ∫ ξ, K u ξ ∂Γ ∂μ.prod μ := by
    refine (integral_congr_ae ?_).trans (integral_integral_swap (f:=fun ξ u => K u ξ) hswap')
    filter_upwards [(integrable_prod_iff hswap'.aestronglyMeasurable).mp hswap' |>.1] with ξ hξ
    rw [integral_prod _ hξ, pair_transform_identity μ f ξ]
  have hek (u : V×V) :
      (∫ ξ, K u ξ ∂Γ) = (f u.1*conj (f u.2))*(kernel b u.1 u.2 : ℂ) := by
    calc
      _ = (f u.1*conj (f u.2)) * (∫ ξ, wave ξ u.1*conj (wave ξ u.2) ∂Γ) :=
        integral_const_mul _ _
      _ = _ := by
        change (f u.1*conj (f u.2)) * (∫ ξ, wave ξ u.1*conj (wave ξ u.2) ∂weightedVolume b) = _
        rw [integral_wave_pair]
        exact congrArg ((f u.1*conj (f u.2))*·) (fourier_weight_eq_kernel hb u.1 u.2)
  have hkcont : Continuous (fun u : V×V => kernel b u.1 u.2) := by unfold kernel; fun_prop
  have hki : Integrable (fun u : V×V => kernel b u.1 u.2) (μ.prod μ) :=
    Integrable.of_bound hkcont.stronglyMeasurable.aestronglyMeasurable _ (Filter.Eventually.of_forall
      fun u => by rw [Real.norm_of_nonneg (kernel_nonneg hb _ _)]; exact kernel_bounded hb _ _)
  have hknorm (u : V×V) : ‖(f u.1*conj (f u.2))*(kernel b u.1 u.2 : ℂ)‖ ≤ kernel b u.1 u.2 := by
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (kernel_nonneg hb _ _)]
    exact mul_le_of_le_one_left (kernel_nonneg hb _ _) (mul_le_one₀ (hF _) (norm_nonneg _) (hF _))
  have he : (↑(∫ ξ, ‖transform μ f ξ‖^2 ∂Γ) : ℂ) =
      ∫ u, (f u.1*conj (f u.2))*(kernel b u.1 u.2 : ℂ) ∂μ.prod μ := by
    exact (integral_ofReal (𝕜:=ℂ) (μ:=Γ) (f:=fun ξ => ‖transform μ f ξ‖^2)).symm.trans
      (hintegral.trans (integral_congr_ae (Filter.Eventually.of_forall hek)))
  have hn : 0≤(∫ ξ, ‖transform μ f ξ‖^2 ∂Γ) := integral_nonneg fun _ => sq_nonneg _
  rw [← integral_prod _ hki]
  calc
    _ = ‖(↑(∫ ξ, ‖transform μ f ξ‖^2 ∂Γ) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg hn]
    _ ≤ _ := by
      rw [he]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hki
        (Filter.Eventually.of_forall hknorm)


omit [FiniteDimensional ℝ V] in
theorem gaussian_kernel_integrable (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0<b) (z : V) : Integrable (kernel b z) μ := by
  have hc : Continuous (kernel b z) := by unfold kernel; fun_prop
  exact Integrable.of_bound hc.stronglyMeasurable.aestronglyMeasurable _
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (kernel_nonneg hb _ _)]; exact kernel_bounded hb _ _)

theorem law_kernel_lintegral_cap (μ : Measure V) {b : ℝ} (hb : 0<b)
    {r : ℝ≥0} (hr : 0<r) (A : ℝ≥0∞) (hA : ∀ z, μ (closedBall z r) ≤ A)
    (z : V) :
    (∫⁻ y, ENNReal.ofReal (kernel b z y) ∂μ) ≤
      ENNReal.ofReal (strength b (Module.finrank ℝ V)) *
        (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
        (1-ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2/b)) *
          ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹ := by
  have hR : 0<(r:ℝ) := by exact_mod_cast hr
  apply lintegral_kernel_shell μ (fun y => ENNReal.ofReal (kernel b z y)) z hR
  · exact dyadic_cap μ hr A hA z
  · intro x
    exact ENNReal.ofReal_le_ofReal (kernel_bounded hb z x)
  · intro n x hx
    refine (ENNReal.ofReal_le_ofReal (kernel_dyadic hb hR z x n hx)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by unfold strength; positivity),ENNReal.ofReal_pow (Real.exp_nonneg _)]

/-- The exact same Gaussian radius bound works for the transform of
a general subprobability multiplied by a uniformly bounded function. -/
theorem frequency_ball_law_cap (μ : Measure V) [IsFiniteMeasure μ] (hμ : μ univ≤1)
    (f : V → ℂ) (hf : Measurable f) (hF : ∀ x, ‖f x‖≤1)
    {b : ℝ} (hb : 0<b) (R : ℝ) {r : ℝ≥0} (hr : 0<r)
    (A : ℝ≥0∞) (hA : ∀ z, μ (closedBall z r)≤A) :
    (∫⁻ ξ in closedBall (0:V) R, ENNReal.ofReal (‖transform μ f ξ‖^2)) ≤
      BothCaps.sourceBudget V b R r A := by
  let W := ENNReal.ofReal (Real.exp (b*R^2))
  let U (ξ : V) := ENNReal.ofReal (‖transform μ f ξ‖^2)
  let Γ := weightedVolume (V:=V) b
  haveI : IsFiniteMeasure Γ := weightedVolume_finite hb
  have hU : Measurable U := ENNReal.measurable_ofReal.comp
    ((transform_law_measurable μ f hf).measurable.norm.pow_const 2)
  have hΓ : (∫⁻ ξ, U ξ ∂Γ) =
      ∫⁻ ξ, ENNReal.ofReal (weight b ξ) * U ξ := by
    change (∫⁻ ξ, U ξ ∂weightedVolume b) = _
    rw [weightedVolume,lintegral_withDensity_eq_lintegral_mul _
      (measurable_weightNN b).coe_nnreal_ennreal hU]
    rfl
  have hWeight : Measurable (fun ξ : V => ENNReal.ofReal (weight b ξ)) := by
    unfold weight
    fun_prop
  have hK : (∫⁻ ξ in closedBall (0:V) R,U ξ) ≤ W*(∫⁻ ξ, U ξ ∂Γ) := by
    rw [hΓ,← lintegral_const_mul W (hWeight.mul hU)]
    calc
      _ ≤ ∫⁻ ξ in closedBall (0:V) R, W*(ENNReal.ofReal (weight b ξ)*U ξ) := by
        apply setLIntegral_mono' isClosed_closedBall.measurableSet
        intro ξ hξ
        rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine (one_mul (U ξ)).symm.le.trans (mul_le_mul_left ?_ _)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_dilated_weight hb.le
          (by simpa only [mem_closedBall,dist_zero_right] using hξ))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hi : Integrable (fun ξ => ‖transform μ f ξ‖^2) Γ := by
    refine Integrable.of_bound ((transform_law_measurable μ f hf).norm.pow 2).aestronglyMeasurable
      ((μ.real univ)^2) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (transform_value_bound μ f hF ξ) 2
  have hγ := ENNReal.ofReal_le_ofReal (gaussian_weighted_law μ f hf hF hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hγ
  have hI : Integrable (fun p : V×V => kernel b p.1 p.2) (μ.prod μ) := by
    have hc : Continuous (fun p : V×V => kernel b p.1 p.2) := by unfold kernel; fun_prop
    exact Integrable.of_bound hc.stronglyMeasurable.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (kernel_nonneg hb _ _)]; exact kernel_bounded hb _ _)
  rw [ofReal_integral_eq_lintegral_ofReal hI.integral_prod_left
    (Filter.Eventually.of_forall fun _ => integral_nonneg (kernel_nonneg hb _))] at hγ
  simp_rw [ofReal_integral_eq_lintegral_ofReal (gaussian_kernel_integrable μ hb _)
    (Filter.Eventually.of_forall fun _ => kernel_nonneg hb _ _)] at hγ
  refine hK.trans (mul_le_mul_right (hγ.trans ?_) _)
  apply (lintegral_mono (fun z => law_kernel_lintegral_cap μ hb hr A hA z)).trans
  rw [lintegral_const]
  exact mul_le_of_le_one_right' hμ

end ConditionalPowers.GaussianLaw
