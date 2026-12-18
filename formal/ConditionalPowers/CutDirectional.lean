import ConditionalPowers.CutAmplitude
import ConditionalPowers.DirectionalIBP

/-! Cutoff derivatives are actual derivatives of the original affine
observations. The Leibniz formula connects them to the uniform
Gaussian energy on bounded linear observation drifts. -/
noncomputable section
namespace ConditionalPowers.CutDirectional
open MeasureTheory Set GaussianPairs ObservedGaussian PhaseDerivatives ParametricWave
  CutAmplitude DirectionalIBP
open scoped ENNReal RealInnerProductSpace ContDiff
variable {X V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def observedDeriv (μ : Measure X) (P : X→V) (T : X→W→L[ℝ] V)
    (m : W) (n : ℕ) (u : W) (ξ : V) : ℂ :=
  iteratedDeriv n (fun t : ℝ => observedTransform μ
    (fun x => (P x+T x u)+t • T x m) 1 ξ) 0

set_option maxHeartbeats 1000000 in
theorem cut_derivative_formula (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (ξ : V) (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ)) (m u : W) (n : ℕ) :
    repeated m n (cutSchwartz μ P hP T ξ hT R hTb χ hχ) u =
      ∑ j∈Finset.range (n+1), n.choose j * repeated m j χ u *
        observedDeriv μ P T m (n-j) u ξ := by
  let A (q : W) := observedTransform μ (fun x => P x+T x q) 1 ξ
  have hA : ContDiff ℝ n (fun t : ℝ => A (u+t • m)) :=
    ((affine_amplitude_smooth μ P hP T ξ hT R hTb).of_le (by exact_mod_cast (ENat.coe_lt_top n).le)).comp (by fun_prop)
  have hC : ContDiff ℝ n (fun t : ℝ => χ (u+t • m)) :=
    (χ.smooth n).comp (by fun_prop)
  rw [repeated_at_line]
  change iteratedDeriv n (fun t : ℝ => χ (u+t • m) * A (u+t • m)) 0 = _
  calc
    _ = ∑ j∈Finset.range (n+1), n.choose j *
        iteratedDeriv j (fun t : ℝ => χ (u+t • m)) 0 *
        iteratedDeriv (n-j) (fun t : ℝ => A (u+t • m)) 0 :=
      iteratedDeriv_fun_mul (x:=0) hC.contDiffAt hA.contDiffAt
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← repeated_at_line]
      have E : (fun t : ℝ => A (u+t • m)) =
          fun t => observedTransform μ (fun x => (P x+T x u)+t • T x m) 1 ξ := by
        funext t
        apply congrArg (fun p : X→V => observedTransform μ p 1 ξ)
        funext x
        rw [map_add,map_smul,add_assoc]
      exact congrArg (fun D : ℝ→ℂ => n.choose j * repeated m j χ u * iteratedDeriv (n-j) D 0) E

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem cutoff_deriv_bound (χ : SchwartzMap W ℂ) (m u : W) (hm : ‖m‖≤1) (n : ℕ) :
    ‖repeated m n χ u‖≤SchwartzMap.seminorm ℝ 0 n χ := by
  rw [repeated_eq_fderiv]
  refine ((iteratedFDeriv ℝ n (χ : W→ℂ) u).le_opNorm _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hm)).trans
    (χ.norm_iteratedFDeriv_le_seminorm ℝ n u)

omit [FiniteDimensional ℝ W] [BorelSpace W] in
theorem observed_deriv_integral (μ : Measure X) [IsFiniteMeasure μ]
    (P : X→V) (hP : Measurable P) (T : X→W→L[ℝ] V)
    (hT : Measurable (fun p : W × X => T p.2 p.1))
    (m : W) (B : ℝ) (hB : ∀ x, ‖T x m‖≤B) (n : ℕ) (u : W) (ξ : V) :
    observedDeriv μ P T m n u ξ =
      observedTransform μ (fun x => P x+T x u)
        (fun x => (frequencyFactor (drift ξ (T x m)))^n) ξ := by
  let Q (x : X) := T x m
  let P' (x : X) := P x+T x u
  have hQ : Measurable Q := hT.comp (measurable_const.prodMk measurable_id)
  have hP' : Measurable P' := hP.add (hT.comp (measurable_const.prodMk measurable_id))
  have hD (x : X) : |drift ξ (Q x)| ≤ 2*Real.pi*‖ξ‖*B := by
    rw [drift,abs_mul,abs_of_nonpos (by nlinarith [Real.pi_pos] : -2*Real.pi≤0),
      show -(-2*Real.pi)=2*Real.pi by ring]
    calc
      _ ≤ (2*Real.pi)*(‖ξ‖*B) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)))
        (mul_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le)
      _ = _ := by ring
  unfold observedDeriv
  change iteratedDeriv n (fun t : ℝ => observedTransform μ
    (fun x => P' x+t • Q x) 1 ξ) 0 = _
  rw [line_observation_derivatives μ P' Q hP' hQ 1 measurable_const ξ n zero_le_one
    (Filter.Eventually.of_forall fun _ => by simp) (Filter.Eventually.of_forall hD)]
  simp only [P',Q,zero_smul,add_zero,Pi.one_apply,one_mul]

omit [FiniteDimensional ℝ W] [BorelSpace W] in
theorem observed_deriv_measurable (μ : Measure X) [IsFiniteMeasure μ]
    (P : X→V) (hP : Measurable P) (T : X→W→L[ℝ] V)
    (hT : Measurable (fun p : W × X => T p.2 p.1))
    (m : W) (B : ℝ) (hB : ∀ x, ‖T x m‖≤B) (n : ℕ) :
    Measurable (fun p : W × V => observedDeriv μ P T m n p.1 p.2) := by
  let U (p : (W × V) × X) := p.1.1
  let Ξ (p : (W × V) × X) := p.1.2
  let Y (p : (W × V) × X) := p.2
  have hu : Measurable U := measurable_fst.fst
  have hξ : Measurable Ξ := measurable_fst.snd
  have hx : Measurable Y := measurable_snd
  have hv : Measurable (fun p => P (Y p)+T (Y p) (U p)) :=
    (hP.comp hx).add (hT.comp (hu.prodMk hx))
  have ht : Measurable (fun p => T (Y p) m) := hT.comp (measurable_const.prodMk hx)
  have hd : Continuous (fun p : V × V => frequencyFactor (drift p.1 p.2)) := by
    unfold frequencyFactor drift
    fun_prop
  have hK : Measurable (fun p => (frequencyFactor (drift (Ξ p) (T (Y p) m)))^n *
      wave (Ξ p) (P (Y p)+T (Y p) (U p))) :=
    (hd.measurable.comp (hξ.prodMk ht)).pow_const _ |>.mul
      (continuous_wave_pair.measurable.comp (hξ.prodMk hv))
  simp_rw [observed_deriv_integral μ P hP T hT m B hB n]
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

end ConditionalPowers.CutDirectional
