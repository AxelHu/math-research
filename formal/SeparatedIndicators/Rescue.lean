import SeparatedIndicators.Box

/-!
Gap support from one later label, with constants valid down to
t = 999/1000. The emergency increment is paid only on an outgoing
selection. This keeps its squared cost cubic in the retained load.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

theorem gap_quadratic {x b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 11/10) :
    Real.sqrt (1+x^2*b^2) ≤ 1+121/200*x^2 := by
  have hq : b^2 ≤ (11/10 : ℝ)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (add_nonneg hb (by norm_num : (0:ℝ) ≤ 11/10))]
  refine (Window.sqrt_step (show 0 ≤ x^2*b^2 by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg x)]

theorem rescue {x b θ z u : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hu : b ≤ 11/10) (hz : 1 ≤ z) (ht : 137/1000 ≤ θ)
    (hg : (x ≤ (415/1000)^2 ∧ 25*u ≤ x) ∨
      (x ≤ (415/1000)^3 ∧ u ≤ 415/1000*x)) :
    Real.sqrt (1+x^2*b^2) ≤ 1+4/5*θ*(x*z-u) := by
  have hm : x ≤ x*z := by
    linarith only [mul_le_mul_of_nonneg_left hz hx]
  have hr : 0 ≤ x*z-u := by
    rcases hg with h|h <;> linarith only [h.2,hm,hx]
  have he := mul_le_mul_of_nonneg_right ht hr
  refine (gap_quadratic hb hu).trans ?_
  rcases hg with h|h <;>
    linarith only [he,hm,h.2,hx,mul_le_mul_of_nonneg_right h.1 hx]

theorem rescue_small {x b θ u : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hu : b ≤ 11/10) (ht : 137/1000 ≤ θ) (hs : x ≤ 25*u) :
    Real.sqrt (1+x^2*b^2) ≤ 1+θ*(3000*u^2) := by
  have hp : 0 ≤ 25*u+x := by linarith only [hx,hs]
  refine (gap_quadratic hb hu).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hs) hp,
    mul_le_mul_of_nonneg_right ht (sq_nonneg u),sq_nonneg u]

theorem raised_price {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1/1000) :
    (u+3000*u^2)^2 ≤ u^2+15000*u^3 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hp 3)]

theorem terminal_iff {x u θ : ℝ} (hx : 0 < x) (ht : 0 < θ) :
    Real.sqrt (1+x^2) ≤ 1+θ*max 0 (x-u) ↔
      u-x+(Real.sqrt (1+x^2)-1)/θ ≤ 0 := by
  have hs : 1 < Real.sqrt (1+x^2) := by
    have he := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
    nlinarith only [he,Real.sqrt_nonneg (1+x^2),sq_pos_of_pos hx]
  rw [show u-x+(Real.sqrt (1+x^2)-1)/θ ≤ 0 ↔
        (Real.sqrt (1+x^2)-1)/θ ≤ x-u by constructor <;> intro h <;> linarith only [h],
      div_le_iff₀ ht]
  rcases le_total u x with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    constructor <;> intro ht' <;> linarith only [ht']
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hf := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le
    constructor <;> intro ht' <;> linarith only [ht',hf,hs]

end SeparatedIndicators.Obstacle
