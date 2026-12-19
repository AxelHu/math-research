import MultiplicativeConvolutions.IntegratedKernelTranslation

/-! The actual pushforward laws of two coupled maps, smoothed with a
kernel, differ by at most the displacement times the L1 derivative
norm. No smoothness of either input law is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.CoupledKernelTaylor
open Set Filter MeasureTheory
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.IntegratedKernelTranslation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [MeasurableSpace X]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smoothLaw_map_eq (μ : Measure X) {F : X→V} (hF : Measurable F) {f : V→ℂ}
    (hf : Continuous f) (x : V) :
    smoothLaw (μ.map F) f x=∫ y,f (x-F y) ∂μ := by
  unfold smoothLaw
  exact integral_map hF.aemeasurable (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

theorem coupled_smoothing_l1_of_translate (μ : Measure X) [IsFiniteMeasure μ]
    {F G : X→V} (hF : Measurable F) (hG : Measurable G)
    {f : V→ℂ} (hf : Continuous f) (hfi : Integrable f)
    {L : ℝ} (hL : 0≤L)
    (hTrans : ∀ p q, (∫ x,‖f (x-p)-f (x-q)‖)≤‖p-q‖*L)
    {K : ℝ} (hK : ∀ x,‖f x‖≤K)
    {ε : ℝ} (hErr : ∀ᵐ y ∂μ,‖F y-G y‖≤ε) :
    (∫ x,‖smoothLaw (μ.map F) f x-smoothLaw (μ.map G) f x‖)≤
      μ.real univ*ε*L := by
  have hμF : IsFiniteMeasure (μ.map F) := inferInstance
  have hμG : IsFiniteMeasure (μ.map G) := inferInstance
  let A (x : V) (y : X) := f (x-F y)-f (x-G y)
  have hJ : Integrable (Function.uncurry A) (volume.prod μ) := by
    have hFI : Integrable (fun (p : V×X)=>f (p.1-F p.2)) (volume.prod μ) := by
      refine (integrable_prod_iff' (hf.measurable.comp
        (measurable_fst.sub (hF.comp measurable_snd))).aestronglyMeasurable).2 ⟨?_,?_⟩
      · exact Eventually.of_forall (fun y=>hfi.comp_sub_right (F y))
      · have H (y : X) : (∫ x,‖f (x-F y)‖)=(∫ x,‖f x‖) :=
          integral_sub_right_eq_self (fun x=>‖f x‖) (F y)
        change Integrable (fun y=>∫ x,‖f (x-F y)‖) μ
        rw [funext H]
        exact integrable_const _
    have hGI : Integrable (fun (p : V×X)=>f (p.1-G p.2)) (volume.prod μ) := by
      refine (integrable_prod_iff' (hf.measurable.comp
        (measurable_fst.sub (hG.comp measurable_snd))).aestronglyMeasurable).2 ⟨?_,?_⟩
      · exact Eventually.of_forall (fun y=>hfi.comp_sub_right (G y))
      · have H (y : X) : (∫ x,‖f (x-G y)‖)=(∫ x,‖f x‖) :=
          integral_sub_right_eq_self (fun x=>‖f x‖) (G y)
        change Integrable (fun y=>∫ x,‖f (x-G y)‖) μ
        rw [funext H]
        exact integrable_const _
    exact hFI.sub hGI
  have hPt (x : V) :
      ‖smoothLaw (μ.map F) f x-smoothLaw (μ.map G) f x‖≤∫ y,‖A x y‖ ∂μ := by
    have hfF : Integrable (fun y=>f (x-F y)) μ :=
      Integrable.of_bound (hf.measurable.comp
        (measurable_const.sub hF)).aestronglyMeasurable K (Eventually.of_forall (fun y=>hK (x-F y)))
    have hfG : Integrable (fun y=>f (x-G y)) μ :=
      Integrable.of_bound (hf.measurable.comp
        (measurable_const.sub hG)).aestronglyMeasurable K (Eventually.of_forall (fun y=>hK (x-G y)))
    rw [smoothLaw_map_eq μ hF hf,smoothLaw_map_eq μ hG hf,←integral_sub hfF hfG]
    exact norm_integral_le_integral_norm _
  calc
    _ ≤ ∫ x,∫ y,‖A x y‖ ∂μ :=
      integral_mono ((smoothLaw_integrable _ hfi hf).sub
        (smoothLaw_integrable _ hfi hf)).norm hJ.norm.integral_prod_left hPt
    _ = ∫ y,∫ x,‖A x y‖ ∂volume ∂μ := integral_integral_swap hJ.norm
    _ ≤ ∫ _ : X,ε*L ∂μ := by
      apply integral_mono_ae hJ.norm.integral_prod_right (integrable_const _)
      filter_upwards [hErr] with y hy
      exact (hTrans (F y) (G y)).trans
        (mul_le_mul_of_nonneg_right hy hL)
    _ = _ := by rw [integral_const,smul_eq_mul,mul_assoc]

theorem coupled_smoothing_l1 (μ : Measure X) [IsFiniteMeasure μ]
    {F G : X→V} (hF : Measurable F) (hG : Measurable G)
    {f : V→ℂ} (hf : ContDiff ℝ 1 f) (hfi : Integrable f)
    (hD : Integrable (fun x=>‖fderiv ℝ f x‖)) {K : ℝ} (hK : ∀ x,‖f x‖≤K)
    {ε : ℝ} (hErr : ∀ᵐ y ∂μ,‖F y-G y‖≤ε) :
    (∫ x,‖smoothLaw (μ.map F) f x-smoothLaw (μ.map G) f x‖)≤
      μ.real univ*ε*(∫ x,‖fderiv ℝ f x‖) :=
  coupled_smoothing_l1_of_translate μ hF hG hf.continuous hfi
    (integral_nonneg (fun _=>norm_nonneg _)) (translated_l1_difference hf hfi hD) hK hErr

end MultiplicativeConvolutions.CoupledKernelTaylor
