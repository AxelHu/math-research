import ConditionalPowers.ActualDerivativeBand
import ConditionalPowers.SpatialBand
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fourier coefficient decay may be proved using only the repeated
directional derivatives toward the given Fourier mode. This avoids
replacing directional estimates by a full Fréchet tensor norm. -/
noncomputable section
namespace ConditionalPowers.DirectionalIBP
open SchwartzMap MeasureTheory LineDeriv Set
open scoped FourierTransform RealInnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def repeated (m : W) : ℕ → SchwartzMap W ℂ → SchwartzMap W ℂ
  | 0 => id
  | n+1 => fun g => ∂_{m} (repeated m n g)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem repeated_eq_fderiv (g : SchwartzMap W ℂ) (m x : W) (n : ℕ) :
    repeated m n g x = iteratedFDeriv ℝ n g x (fun _ => m) := by
  induction n generalizing x with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated,SchwartzMap.lineDerivOp_apply_eq_fderiv,iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply]
    · rw [show (repeated m n g : W→ℂ) = fun y => iteratedFDeriv ℝ n g y (fun _ => m) from funext ih]
      have e : Fin.tail (fun _ : Fin (n+1) => m) = (fun _ : Fin n => m) := by ext; rfl
      rw [e]
    · exact (g.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top n) x

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem repeated_at_line (g : SchwartzMap W ℂ) (m x : W) (n : ℕ) :
    repeated m n g x = iteratedDeriv n (fun t : ℝ => g (x+t • m)) 0 := by
  let L : ℝ →L[ℝ] W := (1 : ℝ →L[ℝ] ℝ).smulRight m
  let f : W→ℂ := fun y => g (x+y)
  have hf : ContDiff ℝ n f :=
    (g.smooth n).comp (contDiff_const.add contDiff_id)
  have hshape : (fun t : ℝ => g (x+t • m)) = f ∘ L := rfl
  rw [hshape,iteratedDeriv, L.iteratedFDeriv_comp_right hf 0 le_rfl, repeated_eq_fderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    f, iteratedFDeriv_comp_add_left,add_zero,L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,one_smul]

theorem repeated_fourier (g : SchwartzMap W ℂ) (m w : W) (n : ℕ) :
    (𝓕 (repeated m n g) : SchwartzMap W ℂ) w =
      ((2*Real.pi*Complex.I)*(⟪w,m⟫:ℝ))^n * (𝓕 g : SchwartzMap W ℂ) w := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated,SchwartzMap.fourier_lineDerivOp_eq]
    have h : (fun a : W => ⟪a,m⟫).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
    simp only [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply h]
    change (2 * (Real.pi:ℂ) * Complex.I) *
      ((↑⟪w,m⟫:ℂ) * (𝓕 (repeated m n g) : SchwartzMap W ℂ) w) = _
    rw [ih,pow_succ]
    ring

/-- Direction selected from the actual frequency: one unit direction
suffices, uniformly including the zero and small Fourier modes. -/
theorem directional_coefficient_bound (g : SchwartzMap W ℂ) (w : W) (n : ℕ) :
    let m := ‖w‖⁻¹ • w
    ‖𝓕 (g : W→ℂ) w‖ ≤ ((2:ℝ)^n/(1+‖w‖)^n)*
      ((∫ u, ‖g u‖)+(∫ u, ‖repeated m n g u‖)) := by
  dsimp only
  let m := ‖w‖⁻¹ • w
  have hG (f : SchwartzMap W ℂ) :
      ‖𝓕 (f : W→ℂ) w‖≤∫ u, ‖f u‖ := by
    rw [Real.fourier_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm ‖𝓕 (g : W→ℂ) w‖]
  by_cases hw : ‖w‖≤1
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show 1+‖w‖≤2 by linarith) n) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left ((hG g).trans (le_add_of_nonneg_right
      (integral_nonneg fun _ => norm_nonneg _))) (by positivity)
  · have hw' : 0<‖w‖ := by linarith
    have hm : ⟪w,m⟫ = ‖w‖ := by
      rw [show m=‖w‖⁻¹ • w by rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    have H := congrArg norm (repeated_fourier g m w n)
    simp only [hm,norm_mul,norm_pow,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),abs_of_nonneg Real.pi_pos.le,
      Complex.norm_two,SchwartzMap.fourier_coe] at H
    have hh : (1+‖w‖)^n ≤ (2*Real.pi*‖w‖)^n := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [Real.pi_gt_three]
    calc
      _ ≤ (2*Real.pi*‖w‖)^n * ‖𝓕 (g : W→ℂ) w‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = ‖𝓕 (repeated m n g : W→ℂ) w‖ := H.symm
      _ ≤ _ := by
        let a : ℝ := ∫ u : W, ‖g u‖
        let b : ℝ := ∫ u : W, ‖repeated m n g u‖
        have ha : 0≤a := integral_nonneg fun _ => norm_nonneg _
        have hb : 0≤b := integral_nonneg fun _ => norm_nonneg _
        exact (hG (repeated m n g)).trans ((le_add_of_nonneg_left ha).trans
          (le_mul_of_one_le_left (add_nonneg ha hb) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))))

end ConditionalPowers.DirectionalIBP
