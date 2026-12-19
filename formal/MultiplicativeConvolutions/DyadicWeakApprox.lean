import MultiplicativeConvolutions.DyadicSchwartzCutoff

/-! The genuine normalized dyadic low-pass family converges weakly
against every bounded continuous test, even for a signed kernel. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicWeakApprox
open Set Filter MeasureTheory Topology
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.DyadicSchwartzCutoff
open scoped SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem test_smoothing (μ : Measure V) [IsFiniteMeasure μ] {f g : V→ℂ}
    (hfc : Continuous f) (hfi : Integrable f) (hgc : Continuous g) (hg : ∀ x,‖g x‖≤1) :
    (∫ x,g x*smoothLaw μ f x)=∫ y,∫ z,g (z+y)*f z ∂volume ∂μ := by
  have hJ : Integrable (Function.uncurry (fun x y=>g x*f (x-y))) (volume.prod μ) :=
    (integrate_translates μ hfi hfc).norm.mono'
      ((hgc.comp continuous_fst).mul (hfc.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall (fun p=>by
        change ‖g p.1*f (p.1-p.2)‖≤‖f (p.1-p.2)‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg _)))
  calc
    _ = ∫ x,∫ y,g x*f (x-y) ∂μ := integral_congr_ae
      (Eventually.of_forall (fun x=>(integral_const_mul _ _).symm))
    _ = ∫ y,∫ x,g x*f (x-y) ∂volume ∂μ := integral_integral_swap hJ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have H := integral_sub_right_eq_self (fun x=>g (x+y)*f x) y (μ:=volume)
      simpa only [sub_add_cancel] using H

theorem test_scaled_smoothing (μ : Measure V) [IsFiniteMeasure μ] {N : ℝ} (hN : 0<N)
    (φ : 𝓢(V,ℂ)) {g : V→ℂ} (hgc : Continuous g) (hg : ∀ x,‖g x‖≤1) :
    (∫ x,g x*smoothLaw μ (scaledBand N φ) x)=
      ∫ y,∫ z,g (N⁻¹•z+y)*φ z ∂volume ∂μ := by
  rw [test_smoothing μ (ScaledBandTaylor.scaledBand_continuous φ)
    (scaledBand_integrable hN φ) hgc hg]
  apply integral_congr_ae
  filter_upwards [] with y
  let H (z : V) := g (N⁻¹•z+y)*φ z
  have HH := Measure.integral_comp_smul_of_nonneg volume H N (hR:=hN.le)
  calc
    _ = ∫ x,((N^Module.finrank ℝ V:ℝ):ℂ)*H (N•x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [H,scaledBand,←mul_smul,inv_mul_cancel₀ hN.ne',one_smul]
      ring
    _ = ((N^Module.finrank ℝ V:ℝ):ℂ)*(∫ x,H (N•x)) := integral_const_mul _ _
    _ = ((N^Module.finrank ℝ V:ℝ):ℂ)*((N^Module.finrank ℝ V)⁻¹ • (∫ x,H x)) :=
      congrArg (fun z : ℂ=>((N^Module.finrank ℝ V:ℝ):ℂ)*z) HH
    _ = _ := by
      have Hs : (N^Module.finrank ℝ V)⁻¹ • (∫ x,H x) =
          (((N^Module.finrank ℝ V)⁻¹:ℝ):ℂ)*(∫ x,H x) := Complex.real_smul
      rw [Hs,←mul_assoc,←Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),Complex.ofReal_one,one_mul]

theorem tendsto_dyadic_weak (μ : Measure V) [IsFiniteMeasure μ]
    {g : V→ℂ} (hgc : Continuous g) (hg : ∀ x,‖g x‖≤1) :
    Tendsto (fun n : ℕ=>∫ x,g x*smoothLaw μ (scaledBand ((2:ℝ)^n) (lowPass V)) x)
      atTop (𝓝 (∫ x,g x ∂μ)) := by
  let S (n : ℕ) (p : V×V) := g (((2:ℝ)^n)⁻¹•p.2+p.1)*lowPass V p.2
  let T (p : V×V) := g p.1*lowPass V p.2
  have hS (n : ℕ) : Continuous (S n) :=
    (hgc.comp ((continuous_const.smul continuous_snd).add continuous_fst)).mul
      ((lowPass V).continuous.comp continuous_snd)
  have hT (p : V×V) : Tendsto (fun n=>S n p) atTop (𝓝 (T p)) := by
    have H : Tendsto (fun n : ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
      simp only [←inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hP := hgc.continuousAt (x:=p.1)
    have hQ : Tendsto (fun n : ℕ=>((2:ℝ)^n)⁻¹•p.2+p.1) atTop (𝓝 p.1) := by
      simpa only [zero_smul,zero_add] using (H.smul tendsto_const_nhds).add
        (tendsto_const_nhds (x:=p.1))
    exact (hP.tendsto.comp hQ).mul_const _
  have hBound : ∀ n,∀ᵐ p ∂μ.prod volume, ‖S n p‖≤‖lowPass V p.2‖ := fun n=>
    Eventually.of_forall (fun p=>by
      change ‖g (((2:ℝ)^n)⁻¹•p.2+p.1)*lowPass V p.2‖≤‖lowPass V p.2‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg _))
  have hI : Integrable (fun p : V×V=>‖lowPass V p.2‖) (μ.prod volume) :=
    (lowPass V).integrable.norm.comp_snd μ
  have H := tendsto_integral_of_dominated_convergence (fun p : V×V=>‖lowPass V p.2‖)
    (fun n=>(hS n).aestronglyMeasurable) hI hBound (Eventually.of_forall hT)
  have he (n : ℕ) : (∫ x,g x*smoothLaw μ (scaledBand ((2:ℝ)^n) (lowPass V)) x) =
      ∫ p,S n p ∂μ.prod volume := by
    rw [test_scaled_smoothing μ (by positivity) (lowPass V) hgc hg]
    refine (integral_prod (S n) (hI.mono' (hS n).aestronglyMeasurable (hBound n))).symm
  have ht : (∫ p,T p ∂μ.prod volume)=(∫ x,g x ∂μ) := by
    calc
      _ = (∫ x,g x ∂μ)*(∫ x,lowPass V x) := integral_prod_mul g (lowPass V)
      _ = _ := by rw [lowPass_normalized,mul_one]
  simpa only [he,ht] using H

end MultiplicativeConvolutions.DyadicWeakApprox
