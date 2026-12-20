import FiniteHeightDeficit.Deficit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity for the two-coordinate slice and its interval integrals. -/

noncomputable section
namespace FiniteHeightDeficit
open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U V W : Ω → ℝ} {p : ℝ}

private theorem max_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |max x y| ≤ max A B := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact hx.trans (le_max_left _ _)

theorem support_continuous (hu : Integrable U μ) (hv : Integrable V μ)
    (hw : Integrable W μ) : Continuous (Function.uncurry (support μ U V W)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let K := |z.1|+1
  let L := |z.2|+1
  have hf : ∀ᶠ x : ℝ × ℝ in 𝓝 z, |x.1| < K :=
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hg : ∀ᶠ x : ℝ × ℝ in 𝓝 z, |x.2| < L :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine continuousAt_of_dominated
    (F := fun x : ℝ × ℝ => row U V W x.1 x.2)
    (bound := fun w => max (max (K*|U w|) (L*|V w|)) |W w|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (row_integrable hu hv hw x.1 x.2).1
  · filter_upwards [hf,hg] with x hx hy
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs]
    apply max_bound _ le_rfl
    apply max_bound
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
  · exact ((hu.abs.const_mul K).sup (hv.abs.const_mul L)).sup hw.abs
  · apply Eventually.of_forall
    intro w
    unfold row
    fun_prop

theorem deficit_continuous (hp : 1 < p) (s : ℝ)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ) :
    Continuous (Function.uncurry (deficit p s μ U V W)) := by
  have hp0 := zero_lt_one.trans hp
  have hn : Continuous (Function.uncurry (normAt p s)) := by
    unfold Function.uncurry normAt
    fun_prop (disch := positivity)
  exact hn.sub (support_continuous hu hv hw)

variable {g : ℝ → ℝ → ℝ}

theorem section_continuous (hg : Continuous (Function.uncurry g)) (x : ℝ) :
    Continuous (g x) :=
  hg.comp (continuous_const.prodMk continuous_id)

theorem partial_continuous (hg : Continuous (Function.uncurry g)) {c d : ℝ} (hcd : c ≤ d) :
    Continuous (fun x => ∫ y in c..d, g x y) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := g) hg (isCompact_Icc (a := c) (b := d))
  simpa only [intervalIntegral.integral_of_le hcd,integral_Icc_eq_integral_Ioc] using h

end FiniteHeightDeficit
