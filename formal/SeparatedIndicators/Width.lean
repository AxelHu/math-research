import SeparatedIndicators.Inverse

/-!
Stability of the width formula at a tie. X and Y are the two
terminal scales and d is the initial deficit of the second source.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

def width (X Y d : ℝ) := min (X+max 0 (X-d)) (2*Y+d)

theorem width_one {X Y d : ℝ} (hy : 0 ≤ Y) (hd : X ≤ d) :
    width X Y d = X := by
  rw [width,max_eq_left (sub_nonpos.mpr hd),add_zero,min_eq_left]
  linarith only [hy,hd]

theorem width_tie {X Y : ℝ} (hx : 0 ≤ X) :
    width X Y 0 = 2*min X Y := by
  rw [width,sub_zero,max_eq_right hx,add_zero,← two_mul]
  rcases le_total X Y with h|h
  · rw [min_eq_left h,min_eq_left (by linarith only [h] : 2*X ≤ 2*Y)]
  · rw [min_eq_right h,min_eq_right (by linarith only [h] : 2*Y ≤ 2*X)]

theorem width_stability {X Y d u v ε : ℝ}
    (he : 0 ≤ ε) (hv : 0 ≤ v)
    (hu : u ≤ X+ε) (hw : v ≤ Y+ε)
    (hc : u-v ≤ d+ε) (ha : 0 < v → d-ε ≤ u-v)
    (hh : X ≤ u+ε ∨ (0 < v ∧ Y ≤ v+ε)) :
    |u+v-width X Y d| ≤ 3*ε := by
  have h0 : 0 ≤ max 0 (X-d) := le_max_left _ _
  have h1 : X-d ≤ max 0 (X-d) := le_max_right _ _
  have hupper : u+v-3*ε ≤ width X Y d := by
    refine le_min ?_ (by linarith only [hw,hc])
    rcases hv.eq_or_lt with h|h
    · linarith only [h,hu,h0,he]
    · linarith only [hu,h1,ha h]
  have hlower : width X Y d ≤ u+v+3*ε := by
    rcases hh with h|h
    · apply (min_le_left _ _).trans
      have hm : max 0 (X-d) ≤ v+2*ε :=
        max_le (by linarith only [hv,he]) (by linarith only [h,hc])
      linarith only [hm,h]
    · apply (min_le_right _ _).trans
      linarith only [ha h.1,h.2]
  rw [abs_le]
  constructor <;> linarith only [hupper,hlower]

theorem pin_derivative {g t a l r : ℝ}
    (hg : 3/4 ≤ g) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : 0 ≤ a) (hb : a ≤ 1/5) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    3/10 ≤ g-(1+t^2)*a+t*(l+r) := by
  have hs : 0 ≤ 1-t^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg zero_le_one ht)]
  linarith only [hg,hb,mul_nonneg hs ha,mul_nonneg ht (add_nonneg hl hr)]

end SeparatedIndicators.Obstacle
