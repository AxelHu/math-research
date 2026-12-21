import Mathlib

/-! Variations of the width equation. The difference of two solutions
has a continuous derivative even for a rough, absolutely continuous wall. -/

noncomputable section

namespace BarrierPhase.WidthFlow

open Real

theorem reciprocal {t C : ℝ} {V W L : ℝ → ℝ}
    (hv : 0 < V t) (hw : 0 < W t) (hne : V t ≠ W t)
    (hd : HasDerivAt (V - W) (C / W t ^ 2 - C / V t ^ 2) t)
    (hl : HasDerivAt L (2 * C * L t / W t ^ 3) t) :
    HasDerivAt (fun u ↦ L u / (V u - W u))
      (C * L t * (2 * V t + W t) / (V t ^ 2 * W t ^ 3)) t := by
  have hs := sub_ne_zero.mpr hne
  convert hl.div hd hs using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem separation {t C : ℝ} {V W : ℝ → ℝ}
    (hv : 0 < V t) (hw : 0 < W t) (hne : V t ≠ W t)
    (hd : HasDerivAt (V - W) (C / W t ^ 2 - C / V t ^ 2) t) :
    HasDerivAt (fun u ↦ log (V u - W u))
      (C * (V t + W t) / (V t ^ 2 * W t ^ 2)) t := by
  have hs := sub_ne_zero.mpr hne
  convert hd.log hs using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

def ratio (s r : ℝ) : ℝ :=
  2 * (1 + r + r ^ 2) * s ^ 2 / (r * (r + (1 + r) * s))

theorem ratio_diag {s : ℝ} (hs : 0 < s) :
    ratio s s = 1 + s * (1 + 2 * s) / (2 + s) := by
  unfold ratio
  field_simp
  ring

theorem ratio_lower {s : ℝ} (hs : 0 < s) : 1 < ratio s s := by
  rw [ratio_diag hs]
  exact lt_add_of_pos_right _ (by positivity)

theorem ratio_upper {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1) :
    ratio s r ≤ 2 := by
  have hr0 := hs.trans_le hsr
  have h₁ : ratio s r ≤ ratio r r := by
    unfold ratio
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_nonneg (sub_nonneg.mpr hsr)
      (show 0 ≤ 2 * (1 + r + r^2) * r^2 * (r + s + (1 + r) * s) by positivity)
    linarith only [h]
  apply h₁.trans
  rw [ratio_diag hr0]
  have h : r * (1 + 2 * r) / (2 + r) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem ratio_identity {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    2 * (1 / r ^ 3 - 1) =
      ratio s r * ((1 / r - 1) / s ^ 2 + (1 / r ^ 2 - 1) / s) := by
  unfold ratio
  field_simp
  ring

theorem variation {a b d C : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    2 * C / b ^ 3 - 2 * C / d ^ 3 =
      ratio (a / d) (b / d) * (C * (b + a) / (b ^ 2 * a ^ 2) -
        C * (d + a) / (d ^ 2 * a ^ 2)) := by
  have e := ratio_identity (div_pos ha hd) (div_pos hb hd)
  calc
    _ = C / d ^ 3 * (2 * (1 / (b / d) ^ 3 - 1)) := by field_simp
    _ = _ := by
      rw [e, mul_left_comm]
      congr 1
      field_simp
      ring

end BarrierPhase.WidthFlow
