import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Function

/-!
The factors 1/24 and 1/12 in the one-dimensional estimates. We assume
the relevant convexity after subtracting a quadratic, so the statements
also cover nonsmooth errors. All integrations are exact.
-/

noncomputable section
namespace FiniteHeightDeficit
open Set MeasureTheory intervalIntegral

variable {a b C : ℝ} {f : ℝ → ℝ}

theorem moment (a b : ℝ) :
    (∫ x in a..b, (x-(a+b)/2)^2) = (b-a)^3 / 12 := by
  rw [integral_comp_sub_right (fun z : ℝ => z^2) ((a+b)/2),integral_pow]
  norm_num
  ring

theorem tangent_lower (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hc : ConvexOn ℝ (Icc a b) (fun x => f x - C/2*x^2)) :
    C*(b-a)^3/24 ≤ ∫ x in a..b, f x := by
  have hr (x : ℝ) (hx : x ∈ Icc a b) : a+b-x ∈ Icc a b :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hm : 0 ≤ f ((a+b)/2) := h0 _ ⟨by linarith,by linarith⟩
  have hh (x : ℝ) (hx : x ∈ Icc a b) :
      C*(x-(a+b)/2)^2 ≤ f x + f (a+b-x) := by
    have h := hc.2 hx (hr x hx)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*x + 1/2*(a+b-x) = (a+b)/2 by ring] at h
    linarith only [h,hm]
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable (fun x => f (a+b-x)) volume a b :=
    (hf.comp (continuousOn_const.sub continuousOn_id) (fun x hx => hr x hx)).intervalIntegrable_of_Icc hab
  have hk : IntervalIntegrable (fun x => C*(x-(a+b)/2)^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he := integral_mono_on hab hk (hi.add hj) hh
  rw [intervalIntegral.integral_add hi hj,integral_comp_sub_left f (a+b),
      show a+b-b = a by ring, show a+b-a = b by ring,
      intervalIntegral.integral_const_mul,moment] at he
  linarith only [he]

theorem chord_point (hab : a < b) (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    (hc : ConcaveOn ℝ (Icc a b) (fun x => f x + C/2*x^2))
    {x : ℝ} (hx : x ∈ Icc a b) :
    C/2*((b-a)^2/4 - (x-(a+b)/2)^2) ≤ f x := by
  have hl := sub_pos.mpr hab
  have hs := div_nonneg (sub_nonneg.mpr hx.2) hl.le
  have ht := div_nonneg (sub_nonneg.mpr hx.1) hl.le
  have h := hc.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    hs ht (by field_simp; ring)
  simp only [smul_eq_mul,show (b-x)/(b-a)*a + (x-a)/(b-a)*b = x by field_simp; ring] at h
  have h1 := mul_nonneg hs ha
  have h2 := mul_nonneg ht hb
  have h3 : C/2*((b-a)^2/4 - (x-(a+b)/2)^2) =
      (b-x)/(b-a)*(C/2*a^2) + (x-a)/(b-a)*(C/2*b^2) - C/2*x^2 := by
    field_simp
    ring
  linarith only [h,h1,h2,h3]

theorem chord_lower (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    (hc : ConcaveOn ℝ (Icc a b) (fun x => f x + C/2*x^2)) :
    C*(b-a)^3/12 ≤ ∫ x in a..b, f x := by
  have hi : IntervalIntegrable (fun x => C/2*((b-a)^2/4 - (x-(a+b)/2)^2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ht : IntervalIntegrable (fun x => (x-(a+b)/2)^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he := integral_mono_on hab.le hi (hf.intervalIntegrable_of_Icc hab.le)
    (fun x hx => chord_point hab ha hb hc hx)
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _) ht,
      intervalIntegral.integral_const,smul_eq_mul,moment] at he
  linarith only [he]

end FiniteHeightDeficit
