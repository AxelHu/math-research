import PeakFlat.PhaseIntegerDistance

/-! The binary digit mask. We keep the complex value as well as the loss
in its modulus, measured using distance to the nearest integer. -/

noncomputable section
namespace PeakDigits
open Real PeakFlat.PhaseIntegerDistance

def residual (x : ℝ) := |x-(round x:ℝ)|

theorem residual_range (x : ℝ) : residual x ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨abs_nonneg _, abs_sub_round x⟩

theorem residual_small {x : ℝ} (hx : |x| < 1/2) : residual x = |x| := by
  rw [residual,round_eq_zero_iff.mpr ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2⟩]
  simp

def mask (p x : ℝ) : ℂ := (1 - (p:ℂ)) + (p:ℂ)*phase x

theorem phase_exponential (x : ℝ) :
    phase x = Complex.exp (((2*π*x:ℝ):ℂ)*Complex.I) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_exponential, Complex.norm_exp_ofReal_mul_I]

theorem mask_int (p : ℝ) (n : ℤ) : mask p (n:ℝ) = 1 := by
  rw [mask,phase,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]
  ring

theorem mask_loss (p x : ℝ) : ‖mask p x‖^2 =
    1 - p*(1-p)*‖phase x - 1‖^2 := by
  have h : (phase x).re*(phase x).re + (phase x).im*(phase x).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm,phase_norm,one_pow]
  simp only [mask, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  linear_combination p*h

theorem mask_sq (p x : ℝ) : ‖mask p x‖^2 =
    1 - 2*p*(1-p)*(1-cos (2*π*residual x)) := by
  have h : (phase x).re*(phase x).re + (phase x).im*(phase x).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm,phase_norm,one_pow]
  have hr : (phase x).re=cos (2*π*residual x) := by
    rw [←phase_period_int x (round x), phase_exponential, Complex.exp_ofReal_mul_I_re]
    unfold residual
    rw [←abs_of_pos (show 0<2*π by positivity)] -- remove the absolute value by evenness
    rw [←abs_mul,cos_abs,abs_of_pos (show 0<2*π by positivity)]
  rw [mask_loss,←hr]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linear_combination (-p*(1-p))*h

variable {p x y : ℝ}

theorem mask_strict (hp : 0<p) (h1 : p<1) (h : residual x < residual y) :
    ‖mask p y‖ < ‖mask p x‖ := by
  have hnp := sub_pos.mpr h1
  have ha (z : ℝ) : 2*π*residual z ∈ Set.Icc 0 π := by
    obtain ⟨hz,hz'⟩ := residual_range z
    exact ⟨by positivity, by nlinarith [pi_pos]⟩
  have hc := strictAntiOn_cos (ha x) (ha y) (mul_lt_mul_of_pos_left h (by positivity))
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mask_sq,mask_sq]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left hc _) (by positivity)) _

theorem mask_compare (hp : 0<p) (h1 : p<1) (h : residual x ≤ residual y) :
    ‖mask p y‖ ≤ ‖mask p x‖ := by
  rcases h.eq_or_lt with he|hl
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [mask_sq,mask_sq,he]
  · exact (mask_strict hp h1 hl).le

theorem mask_le_one (hp : 0<p) (h1 : p<1) (x : ℝ) : ‖mask p x‖≤1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  have hnp := sub_pos.mpr h1
  rw [mask_loss,one_pow]
  exact sub_le_self _ (by positivity)

theorem mask_pos (hp : 0<p) (h1 : p<1) (hx : |x| < 1/2) : 0<‖mask p x‖ := by
  have hh : residual (1/2) = 1/2 := by
    norm_num [residual,round_eq]
  apply lt_of_le_of_lt (norm_nonneg (mask p (1/2)))
  exact mask_strict hp h1 (by rw [residual_small hx,hh]; exact hx)

end PeakDigits
