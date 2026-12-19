import PeakCoeff.Digits.LockConstants
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Uniform elementary trigonometric estimates for every base ≥ 3. -/

noncomputable section
namespace PeakWindow
open Real Set

theorem sine_chord {x : ℝ} (hx : 0≤x) (hx' : x≤π/3) : (4/5)*x ≤ sin x := by
  have hb : 0<π/3 := by positivity
  let t := x/(π/3)
  have ht : 0≤t := div_nonneg hx hb.le
  have ht' : t≤1 := (div_le_one hb).mpr hx'
  have he : t*(π/3)=x := div_mul_cancel₀ _ hb.ne'
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show π/3 ∈ Icc (0:ℝ) π from ⟨hb.le,by linarith [pi_pos]⟩)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,he,sin_zero,sin_pi_div_three] at hc
  have hr : (17:ℝ)/10<√3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hl : 4/5*(π/3) ≤ √3/2 := by linarith [pi_lt_d2]
  exact le_trans (by linarith only [he,mul_le_mul_of_nonneg_left hl ht] :
    (4/5)*x ≤ t*(√3/2)) hc

theorem sine_secant {x y : ℝ} (hx : -(π/4)≤x) (hxy : x≤y) (hy : y≤π/4) :
    (2/3)*(y-x) ≤ sin y-sin x := by
  let f : ℝ → ℝ := fun t => sin t - (2/3)*t
  have h : StrictMonoOn f (Icc (-(π/4)) (π/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold f; fun_prop)
    rw [interior_Icc]
    rintro t ⟨ht,ht'⟩
    have he : deriv f t = cos t - (2/3)*1 :=
      ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).const_mul (2/3))).deriv
    rw [he]
    have hc := Real.strictAntiOn_cos
      (show |t| ∈ Icc 0 π from ⟨abs_nonneg _,by rw [abs_le]; constructor <;> linarith [pi_pos]⟩)
      (show π/4 ∈ Icc (0:ℝ) π by constructor <;> linarith [pi_pos]) (abs_lt.mpr ⟨ht,ht'⟩)
    rw [cos_abs,cos_pi_div_four] at hc
    have hr : (7:ℝ)/5<√2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hm := h.monotoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy
  unfold f at hm
  linarith

theorem sine_far {x b : ℝ} (hb : 0<b) (hb' : b≤π/3) (hx : π/4≤x) (hx' : x≤π-b) :
    (2/3)*b ≤ sin x := by
  rcases le_total x (π/2) with h|h
  · have hc := strictMonoOn_sin.monotoneOn
      (show π/4 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
      (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith,h⟩) hx
    rw [sin_pi_div_four] at hc
    have hr : (7:ℝ)/5<√2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith [pi_lt_d2]
  · rw [←sin_pi_sub]
    have hc := strictMonoOn_sin.monotoneOn
      (show b ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
      (show π-x ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
      (by linarith)
    linarith [sine_chord hb.le hb']

end PeakWindow
