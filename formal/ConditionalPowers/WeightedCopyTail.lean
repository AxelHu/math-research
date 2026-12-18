import ConditionalPowers.CopySmallBall

/-! Exact Gaussian integrals for the retained finite-copy law.
The exterior frequency error is isolated in an explicit term;
the Gaussian characteristic estimate is needed only up to its
available frequency radius. -/
noncomputable section
namespace ConditionalPowers.WeightedCopyTail
open MeasureTheory Metric GaussianPairs GaussianPower GaussianMajorant CopySmallBall
open scoped NNReal ENNReal
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_weight_integrable {b : ℝ} (hb : 0<b) :
    Integrable (weight b : V→ℝ) volume := by
  letI : IsFiniteMeasure (weightedVolume b : Measure V) := weightedVolume_finite hb
  have H := integrable_const (μ:=(weightedVolume b : Measure V)) (1:ℝ)
  rw [weightedVolume,integrable_withDensity_iff_integrable_smul (measurable_weightNN b)] at H
  refine H.congr (Filter.Eventually.of_forall fun x=>?_ )
  change (weightNN b x : ℝ) * 1 = weight b x
  rw [mul_one,weightNN,Real.coe_toNNReal _ (Real.exp_nonneg _)]
  rfl

theorem gaussian_weight_integral {b : ℝ} (hb : 0<b) :
    (∫ ξ : V,weight b ξ) = strength b (Module.finrank ℝ V) := by
  have h := norm_integral_wave_pair hb (0:V) 0
  have hw (ξ : V) : wave ξ 0*starRingEnd ℂ (wave ξ 0)=1 := by simp [wave]
  simp_rw [hw] at h
  rw [integral_const] at h
  change ‖(((weightedVolume b : Measure V).real Set.univ : ℝ):ℂ)*1‖ = _ at h
  rw [mul_one,Complex.norm_real] at h
  have hnn : 0≤(weightedVolume b : Measure V).real Set.univ := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnn] at h
  have e := integral_withDensity_eq_integral_smul
    (μ:=(volume : Measure V)) (measurable_weightNN b) (fun _ : V=>(1:ℝ))
  simp only [NNReal.smul_def,weightNN,Real.coe_toNNReal _ (Real.exp_nonneg _),smul_eq_mul,mul_one] at e
  rw [integral_const,smul_eq_mul,mul_one] at e
  change (∫ ξ : V,Real.exp (-b * ‖ξ‖^2)) = _
  rw [← e]
  simpa only [weightedVolume,kernel,dist_self,zero_pow (by norm_num : (2:ℕ)≠0),
    mul_zero,zero_div,Real.exp_zero,mul_one] using h

theorem weighted_frequency_tail (f : V→ℝ) (hf : Measurable f)
    (hf₀ : ∀ x,0≤f x) (hf₁ : ∀ x,f x≤1)
    {a b R : ℝ} (ha : 0<a) (hb : 0<b) (hR : 0≤R)
    (hnear : ∀ ξ : V,‖ξ‖≤R → f ξ≤weight a ξ) :
    (∫ ξ,f ξ ∂weightedVolume b) ≤
      strength a (Module.finrank ℝ V)+
        Real.exp (-(b/2)*R^2)*strength (b/2) (Module.finrank ℝ V) := by
  let B := Real.exp (-(b/2)*R^2)
  have hB : 0≤B := Real.exp_nonneg _
  have hS := gaussian_weight_integrable (V:=V) hb
  have hW := gaussian_weight_integrable (V:=V) (by linarith : 0<b/2)
  have hA := gaussian_weight_integrable (V:=V) ha
  have hp (ξ : V) : weight b ξ*f ξ ≤ weight a ξ+B*weight (b/2) ξ := by
    have hn : 0≤weight b ξ := Real.exp_nonneg _
    by_cases h : ‖ξ‖≤R
    · have h1 : weight b ξ≤1 := by
        unfold weight
        exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hb.le (sq_nonneg ‖ξ‖)])
      exact ((mul_le_of_le_one_left (hf₀ ξ) h1).trans (hnear ξ h)).trans
        (le_add_of_nonneg_right (mul_nonneg hB (Real.exp_nonneg _)))
    · have hX : R^2≤‖ξ‖^2 := pow_le_pow_left₀ hR (le_of_not_ge h) 2
      have hex : weight b ξ≤B*weight (b/2) ξ := by
        unfold weight B
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hX hb.le])
      exact ((mul_le_of_le_one_right hn (hf₁ ξ)).trans hex).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hI : Integrable (fun ξ=>weight b ξ*f ξ) volume := by
    apply hS.mono' ((show Measurable (weight b : V→ℝ) by unfold weight;fun_prop).mul hf).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ=>by
      have hnon : 0≤weight b ξ := Real.exp_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hnon (hf₀ ξ))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (hf₁ ξ)
  rw [weightedVolume,integral_withDensity_eq_integral_smul (measurable_weightNN b)]
  simp only [NNReal.smul_def,weightNN,Real.coe_toNNReal _ (Real.exp_nonneg _)]
  change (∫ ξ,weight b ξ*f ξ)≤_
  refine (integral_mono hI (hA.add (hW.const_mul B)) hp).trans_eq ?_
  change (∫ ξ : V,weight a ξ+B*weight (b/2) ξ)=_
  rw [integral_add hA (hW.const_mul B),integral_const_mul,gaussian_weight_integral ha,
    gaussian_weight_integral (by linarith : 0<b/2)]

end ConditionalPowers.WeightedCopyTail
