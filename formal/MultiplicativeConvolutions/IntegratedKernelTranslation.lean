import MultiplicativeConvolutions.ScaledSchwartzBands
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A spatial displacement costs at most its length times the L1
norm of the derivative, using the actual line segment and Fubini. -/
noncomputable section
namespace MultiplicativeConvolutions.IntegratedKernelTranslation
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.ScaledSchwartzBands
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem translated_l1_difference {f : V→ℂ} (hf : ContDiff ℝ 1 f) (hfi : Integrable f)
    (hD : Integrable (fun x=>‖fderiv ℝ f x‖)) (p q : V) :
    (∫ x,‖f (x-p)-f (x-q)‖)≤‖p-q‖*(∫ x,‖fderiv ℝ f x‖) := by
  let u := p-q
  let path (x : V) (t : ℝ) := x-p+t•u
  let d (x : V) (t : ℝ) := fderiv ℝ f (path x t) u
  let G (x : V) (t : ℝ) := ‖fderiv ℝ f (path x t)‖
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hPath : Continuous (Function.uncurry path) :=
    (continuous_fst.sub continuous_const).add (continuous_snd.smul continuous_const)
  have hJoint : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    have hC : Continuous (Function.uncurry G) := (hc.comp hPath).norm
    refine (integrable_prod_iff' hC.aestronglyMeasurable).2 ⟨?_,?_⟩
    · filter_upwards [] with t
      have he (x : V) : path x t=x+(-p+t•u) := by dsimp [path]; abel
      simpa only [Function.uncurry,G,he] using hD.comp_add_right (-p+t•u)
    · have he (x : V) (t : ℝ) : path x t=x+(-p+t•u) := by dsimp [path]; abel
      have hE : (fun t : ℝ=>∫ x,‖G x t‖)=(fun _=>∫ x,‖fderiv ℝ f x‖) := by
        funext t
        simp only [G,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),he]
        exact integral_add_right_eq_self (fun x=>‖fderiv ℝ f x‖) (-p+t•u)
      simp only [Function.uncurry]
      rw [hE]
      exact integrable_const _
  have hMain (x : V) : ‖f (x-p)-f (x-q)‖≤∫ t in Ioc (0:ℝ) 1,G x t*‖u‖ := by
    have hp0 : path x 0=x-p := by simp [path]
    have hp1 : path x 1=x-q := by dsimp [path,u]; simp only [one_smul]; abel
    have hDer (t : ℝ) : HasDerivAt (fun v=>f (path x v)) (d x t) t := by
      have hh : HasDerivAt (path x) u t := by
        simpa only [zero_add,one_smul,id_eq,path,Pi.add_def] using (hasDerivAt_const t (x-p)).add ((hasDerivAt_id t).smul_const u)
      exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hh)
    have hDc : Continuous (d x) :=
      (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hGc : Continuous (G x) :=
      (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hDer t)
      (hDc.intervalIntegrable (0:ℝ) 1)
    rw [intervalIntegral.integral_of_le zero_le_one,hp1,hp0] at H
    rw [norm_sub_rev,←H]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono (hDc.norm.intervalIntegrable 0 1).1
      ((hGc.mul continuous_const).intervalIntegrable 0 1).1 (fun _=>ContinuousLinearMap.le_opNorm _ _)
  calc
    _ ≤ ∫ x,∫ t in Ioc (0:ℝ) 1,G x t*‖u‖ :=
      integral_mono ((hfi.comp_sub_right p).sub (hfi.comp_sub_right q)).norm
        (by simpa only [integral_mul_const] using hJoint.integral_prod_left.mul_const ‖u‖) hMain
    _ = ‖u‖*(∫ x,∫ t in Ioc (0:ℝ) 1,G x t) := by
      simp_rw [integral_mul_const]
      exact mul_comm _ _
    _ = ‖u‖*(∫ t in Ioc (0:ℝ) 1,∫ x,G x t) := by
      congr 1
      exact integral_integral_swap hJoint
    _ = _ := by
      have he (x : V) (t : ℝ) : path x t=x+(-p+t•u) := by dsimp [path]; abel
      have hE (t : ℝ) : (∫ x,G x t)=(∫ x,‖fderiv ℝ f x‖) := by
        simp only [G,he]
        exact integral_add_right_eq_self (fun x=>‖fderiv ℝ f x‖) (-p+t•u)
      simp only [hE,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (by norm_num : 0≤(1:ℝ)),one_smul,u]

end MultiplicativeConvolutions.IntegratedKernelTranslation
