import EntropyIncrements.Heat.Projection

/-!
# The low and high signal limits at fixed noise

At low signal every translated component has the same limit. At high signal
the components with an exactly matching signal value survive, with their
combined mass. This handles repeated labels without a decoding convention.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Topology

namespace EntropyIncrements.Gauss

private def firstBell (x : ℝ) : ℝ := bell x * (-x)

private theorem firstBell_continuous : Continuous firstBell := by
  unfold firstBell bell
  fun_prop

/-- Both the density kernel and its signed first moment vanish at either end. -/
private theorem kernels_vanish (f : ℝ → ℝ)
    (hf : Tendsto (fun t => |f t|) atTop atTop) :
    Tendsto (fun t => bell (f t)) atTop (𝓝 0) ∧
      Tendsto (fun t => firstBell (f t)) atTop (𝓝 0) := by
  have hm : Tendsto (fun t => bell (f t) * |f t|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t =>
      mul_nonneg (bell_pos _).le (abs_nonneg _)) ?_ (hf.const_div_atTop 2)
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with t ht
    rw [le_div_iff₀ ht, mul_assoc, ← sq, sq_abs, mul_comm]
    simpa only [bell, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero, mul_one, sub_zero] using bell_sq_diff_le (f t) 0
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => (bell_pos _).le) ?_ hm
    filter_upwards [hf.eventually (eventually_ge_atTop 1)] with t ht
    exact le_mul_of_one_le_right (bell_pos _).le ht
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, firstBell, abs_mul, abs_neg,
      abs_of_pos (bell_pos _)] using hm

private theorem escape (g a b : ℝ) (h : b ≠ a) :
    Tendsto (fun t => |g + exp t * a - exp t * b|) atTop atTop := by
  have hfun : (fun t => |g + exp t * a - exp t * b|) =
      fun t => |g + exp t * (a - b)| := by
    funext t
    rw [mul_sub, ← add_sub_assoc]
  rw [hfun]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_left atTop g
      (Real.tendsto_exp_atTop.atTop_mul_const (sub_pos.mpr hlt)))
  · exact tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_left atTop g
      (Real.tendsto_exp_atTop.atTop_mul_const_of_neg (sub_neg.mpr hgt)))

variable {Ω : Type*} [Fintype Ω] (w Y : Ω → ℝ)

private def shiftedSum (f : ℝ → ℝ) (i : Ω) (g t : ℝ) : ℝ :=
  ∑ j, w j * f (g + exp t * Y i - exp t * Y j)

private theorem shiftedSum_start (hw1 : ∑ j, w j = 1)
    (f : ℝ → ℝ) (hf : Continuous f) (i : Ω) (g : ℝ) :
    Tendsto (shiftedSum w Y f i g) atBot (𝓝 (f g)) := by
  have h : (∑ j, w j * f g) = f g := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [← h]
  unfold shiftedSum
  refine tendsto_finset_sum univ fun j _ => Tendsto.const_mul (w j) ?_
  have harg : Tendsto (fun t => g + exp t * Y i - exp t * Y j) atBot (𝓝 g) := by
    have hlim := ((Real.tendsto_exp_atBot.mul_const (Y i)).const_add g).sub
      (Real.tendsto_exp_atBot.mul_const (Y j))
    simpa only [zero_mul, add_zero, sub_zero] using hlim
  exact (hf.tendsto _).comp harg

private theorem shiftedSum_finish (f : ℝ → ℝ)
    (hf : ∀ z : ℝ → ℝ, Tendsto (fun t => |z t|) atTop atTop →
      Tendsto (fun t => f (z t)) atTop (𝓝 0)) (i : Ω) (g : ℝ) :
    Tendsto (shiftedSum w Y f i g) atTop (𝓝 (atom w Y i * f g)) := by
  unfold shiftedSum atom
  rw [Finset.sum_mul]
  refine tendsto_finset_sum univ fun j _ => ?_
  by_cases h : Y j = Y i
  · simp only [h, add_sub_cancel_right]
    exact tendsto_const_nhds
  · rw [if_neg h, zero_mul]
    have hlim := (hf _ (escape g (Y i) (Y j) h)).const_mul (w j)
    simpa only [mul_zero] using hlim

private theorem sample_ratio (t : ℝ) (i : Ω) (g : ℝ) :
    sample w Y t i g =
    shiftedSum w Y firstBell i g t / shiftedSum w Y bell i g t := by
  unfold sample score mix shiftedSum firstBell
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_sub, mul_assoc]

theorem info_start (hw1 : ∑ j, w j = 1) (i : Ω) (g : ℝ) :
    Tendsto (fun t => info w Y i t g) atBot (𝓝 0) := by
  have hm := shiftedSum_start w Y hw1 bell bell_continuous i g
  have hd := (tendsto_const_nhds (x := bell g)).div hm (bell_pos g).ne'
  rw [div_self (bell_pos g).ne'] at hd
  simpa only [Pi.div_apply, Real.log_one, info, mix, shiftedSum] using hd.log one_ne_zero

theorem info_finish (hw : ∀ j, 0 < w j) (i : Ω) (g : ℝ) :
    Tendsto (fun t => info w Y i t g) atTop (𝓝 (-log (atom w Y i))) := by
  have hm := shiftedSum_finish w Y bell (fun z hz => (kernels_vanish z hz).1) i g
  have ha := atom_pos w Y hw i
  have hd := (tendsto_const_nhds (x := bell g)).div hm (mul_pos ha (bell_pos g)).ne'
  have he : bell g / (atom w Y i * bell g) = (atom w Y i)⁻¹ := by
    have hg := (bell_pos g).ne'
    field_simp
  rw [he] at hd
  simpa only [Pi.div_apply, Real.log_inv, info, mix, shiftedSum] using
    hd.log (inv_ne_zero ha.ne')

theorem sample_start (hw1 : ∑ j, w j = 1) (i : Ω) (g : ℝ) :
    Tendsto (fun t => sample w Y t i g) atBot (𝓝 (-g)) := by
  have hm := shiftedSum_start w Y hw1 bell bell_continuous i g
  have hn := shiftedSum_start w Y hw1 firstBell firstBell_continuous i g
  have hd := hn.div hm (bell_pos g).ne'
  have he : firstBell g / bell g = -g := by
    unfold firstBell
    exact mul_div_cancel_left₀ _ (bell_pos g).ne'
  rw [he] at hd
  simp only [sample_ratio]
  exact hd

theorem sample_finish (hw : ∀ j, 0 < w j) (i : Ω) (g : ℝ) :
    Tendsto (fun t => sample w Y t i g) atTop (𝓝 (-g)) := by
  have hm := shiftedSum_finish w Y bell (fun z hz => (kernels_vanish z hz).1) i g
  have hn := shiftedSum_finish w Y firstBell (fun z hz => (kernels_vanish z hz).2) i g
  have ha := atom_pos w Y hw i
  have hd := hn.div hm (mul_pos ha (bell_pos g)).ne'
  have he : atom w Y i * firstBell g / (atom w Y i * bell g) = -g := by
    unfold firstBell
    rw [← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_pos ha (bell_pos g)).ne'
  rw [he] at hd
  simp only [sample_ratio]
  exact hd

end EntropyIncrements.Gauss
