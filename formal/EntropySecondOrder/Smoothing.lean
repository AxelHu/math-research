import EntropySecondOrder.Translate
import EntropySecondOrder.Envelope

/-!
# Averaging a first-coordinate deficit over later times
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

def smooth (f : ℝ → ℝ) (t : ℝ) := ∫ u, kernel u * f (t+u) ∂halfLine

variable {f : ℝ → ℝ}

theorem smooth_int (hf : Integrable f) (hc : Continuous f) : Integrable (smooth f) :=
  (shift_integrable kernel_cont kernel_int hc hf).integral_prod_left

theorem smooth_mass (hf : Integrable f) (hc : Continuous f) :
    ∫ t, smooth f t = ∫ t, f t := by
  unfold smooth
  rw [shift_mass kernel_cont kernel_int hc hf, kernel_mass, one_mul]

theorem smooth_point_int (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1) (t : ℝ) :
    Integrable (fun u => kernel u * f (t+u)) halfLine :=
  kernel_int.mul_bdd (hc.comp (continuous_const.add continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun u => hb (t+u))

theorem smooth_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (hl : ∀ u, Tendsto (fun t => f (t+u)) l (𝓝 0)) :
    Tendsto (smooth f) l (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := halfLine) (F := fun t u => kernel u * f (t+u)) (f := fun _ => (0:ℝ))
    kernel (Eventually.of_forall fun t => (smooth_point_int hc hb t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun u => by
      rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg _)]
      exact mul_le_of_le_one_right (kernel_nonneg u) (hb (t+u)))
    kernel_int (Eventually.of_forall fun u => by simpa using (hl u).const_mul (kernel u))
  rw [integral_zero] at ht
  exact ht

theorem middle_difference {d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (hi : Integrable d) (cd : Continuous d) (hf : Integrable f)
    (hb : ∀ t, ‖f t‖ ≤ 1) :
    ∫ t, |smooth f t - f (t+mid)| ≤ mid * ∫ t, |d t| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let W (t u : ℝ) := kernel u * f (t+u) - kernel u * f (t+mid)
  have hj : Integrable (Function.uncurry fun t u => kernel u * f (t+mid))
      (volume.prod halfLine) := by
    have hm : Continuous (Function.uncurry fun t u => kernel u * f (t+mid)) :=
      (kernel_cont.comp continuous_snd).mul (hc.comp (continuous_fst.add continuous_const))
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun u => (hf.comp_add_right mid).const_mul (kernel u),?_⟩
    apply (kernel_int.norm.mul_const (∫ t, ‖f (t+mid)‖)).congr
    filter_upwards with u
    simp only [Function.uncurry,norm_mul,integral_const_mul]
  have hw : Integrable (Function.uncurry W) (volume.prod halfLine) :=
    (shift_integrable kernel_cont kernel_int hc hf).sub hj
  have hn : Integrable (Function.uncurry fun t u => ‖W t u‖) (volume.prod halfLine) := hw.norm
  have hh : Integrable (fun t => |smooth f t - f (t+mid)|) :=
    ((smooth_int hf hc).sub (hf.comp_add_right mid)).abs
  refine (integral_mono hh hn.integral_prod_left ?_).trans ?_
  · intro t
    have he : ∫ u, W t u ∂halfLine = smooth f t - f (t+mid) := by
      unfold W
      rw [integral_sub (smooth_point_int hc hb t) (kernel_int.mul_const _),
        integral_mul_const,kernel_mass,one_mul]
      rfl
    change |smooth f t - f (t+mid)| ≤ ∫ u, ‖W t u‖ ∂halfLine
    rw [← he,← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  · change (∫ t, ∫ u, ‖W t u‖ ∂halfLine) ≤ _
    rw [integral_integral_swap hn]
    refine (integral_mono hn.integral_prod_right
      (median_integrable.mul_const (∫ t, |d t|)) ?_).trans ?_
    · intro u
      change ∫ t, ‖W t u‖ ≤ (kernel u * |u-mid|) * ∫ t, |d t|
      simp only [W, ← mul_sub, norm_mul, Real.norm_of_nonneg (kernel_nonneg u),
        Real.norm_eq_abs]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (translation hd hi cd hf u mid) (kernel_nonneg _)
    · rw [integral_mul_const,median_cost]

end EntropySecondOrder
