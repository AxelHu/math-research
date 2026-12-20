import BooleanMixing.Spectrum
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! The derivative of the infinite transform on a disk about a real point
in a gap between its poles. -/

noncomputable section
namespace BooleanMixing.Spectrum

open Filter Set Topology Metric

variable (S : Spectrum)

def slopeTerm (i : ℕ) (z : ℂ) : ℂ :=
  ↑(S.weight i * S.pole i) / ((S.pole i : ℂ) - z)^2

theorem term_deriv (i : ℕ) (z : ℂ) (h : (S.pole i : ℂ) - z ≠ 0) :
    HasDerivAt (S.cterm i) (S.slopeTerm i z) z := by
  have hn := (hasDerivAt_const z (↑(S.weight i * S.pole i) : ℂ))
  have hd := (hasDerivAt_const z (S.pole i : ℂ)).sub (hasDerivAt_id' z)
  simpa only [slopeTerm, Pi.sub_apply, zero_mul, zero_sub, mul_neg, mul_one,
    neg_neg] using hn.div hd h

theorem isolation {n : ℕ} {x : ℝ} (hx : x ∈ S.gap n) :
    ∃ r : ℝ, 0 < r ∧ ∀ i z, z ∈ ball (x : ℂ) r → r ≤ ‖(S.pole i : ℂ) - z‖ := by
  let r := min (x - S.pole n) (S.pole (n+1) - x) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  refine ⟨r, hr, ?_⟩
  intro i z hz
  have ha : 2*r ≤ ‖(S.pole i : ℂ) - (x : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt i n with h | h
    · have hb := min_le_left (x - S.pole n) (S.pole (n+1) - x)
      unfold r
      linarith only [hb, S.ordered.monotone h, neg_le_abs (S.pole i - x)]
    · have hb := min_le_right (x - S.pole n) (S.pole (n+1) - x)
      unfold r
      linarith only [hb, S.ordered.monotone (show n+1 ≤ i from h), le_abs_self (S.pole i - x)]
  rw [mem_ball, dist_eq_norm] at hz
  have ht := dist_triangle (S.pole i : ℂ) z (x : ℂ)
  simp only [dist_eq_norm] at ht
  linarith only [ha, hz, ht]

theorem slope_bound {r : ℝ} (hr : 0 < r) {x z : ℂ} (hz : z ∈ ball x r) (i : ℕ)
    (h : r ≤ ‖(S.pole i : ℂ) - z‖) :
    ‖S.slopeTerm i z‖ ≤ ((2*r + ‖x‖) / r^2) * S.weight i := by
  let d := ‖(S.pole i : ℂ) - z‖
  have hd : 0 < d := lt_of_lt_of_le hr h
  have hw := S.positive i
  have hp := S.pos i
  have hu : S.pole i ≤ d + r + ‖x‖ := by
    have h1 := norm_sub_norm_le (S.pole i : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h1
    rw [mem_ball, dist_eq_norm] at hz
    unfold d
    linarith only [h1, hz, norm_sub_norm_le z x]
  have hmul : S.pole i * r ≤ (2*r + ‖x‖) * d := by
    have hrd : r ≤ d := h
    nlinarith only [mul_le_mul_of_nonneg_right hu hr.le,
      mul_le_mul_of_nonneg_right hrd hr.le, mul_le_mul_of_nonneg_right hrd (norm_nonneg x)]
  have hsq : S.pole i / d^2 ≤ (2*r + ‖x‖) / r^2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hr), pow_two, pow_two]
    calc
      _ = S.pole i * r * r := by ring
      _ ≤ ((2*r + ‖x‖) * d) * d := mul_le_mul hmul h hr.le (by positivity)
      _ = _ := by ring
  rw [slopeTerm, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hw hp), mul_comm (S.weight i), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hsq hw.le

theorem gap_deriv {n : ℕ} {x : ℝ} (hx : x ∈ S.gap n) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt S.complexSeries (d : ℂ) (x : ℂ) := by
  obtain ⟨r, hr, h⟩ := S.isolation hx
  let c := (2*r + ‖(x : ℂ)‖) / r^2
  have hs : Summable (fun i => c * S.weight i) := S.mass.summable.mul_left _
  have hbola := mem_ball_self (x := (x : ℂ)) hr
  have hb (i : ℕ) (z : ℂ) (hz : z ∈ ball (x : ℂ) r) :
      ‖S.slopeTerm i z‖ ≤ c * S.weight i := S.slope_bound hr hz i (h i z hz)
  have ht (i : ℕ) (z : ℂ) (hz : z ∈ ball (x : ℂ) r) :
      HasDerivAt (S.cterm i) (S.slopeTerm i z) z :=
    S.term_deriv i z (norm_pos_iff.mp (hr.trans_le (h i z hz)))
  have hder := hasDerivAt_tsum_of_isPreconnected hs isOpen_ball
    (convex_ball _ _).isPreconnected ht hb hbola (S.complex_summable x) hbola
  let a := fun i => S.weight i * S.pole i / (S.pole i - x)^2
  have ha (i : ℕ) : 0 < a i :=
    div_pos (mul_pos (S.positive i) (S.pos i)) (sq_pos_of_ne_zero (S.apart hx))
  have he (i : ℕ) : S.slopeTerm i x = ↑(a i) := by
    simp only [slopeTerm, a, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub]
  have hsa : Summable a := by
    apply Complex.summable_ofReal.mp
    apply Summable.of_norm_bounded hs
    intro i
    rw [← he]
    exact hb i x hbola
  refine ⟨∑' i, a i, hsa.tsum_pos (fun i => (ha i).le) 0 (ha 0), ?_⟩
  simpa only [complexSeries, Complex.ofReal_tsum, he] using hder

theorem real_deriv {n : ℕ} {x : ℝ} (hx : x ∈ S.gap n) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt S.series d x := by
  obtain ⟨d, hd, h⟩ := S.gap_deriv hx
  refine ⟨d, hd, ?_⟩
  simpa only [S.real_axis, Complex.ofReal_re] using h.real_of_complex

theorem gap_continuous (n : ℕ) : ContinuousOn S.series (S.gap n) := by
  intro x hx
  obtain ⟨d, _, hd⟩ := S.real_deriv hx
  exact hd.continuousAt.continuousWithinAt

theorem increasing (n : ℕ) : StrictMonoOn S.series (S.gap n) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (S.gap_continuous n)
  intro x hx
  obtain ⟨d, hd, h⟩ := S.real_deriv (n := n) (interior_subset (s := S.gap n) hx)
  rwa [h.deriv]

end BooleanMixing.Spectrum
