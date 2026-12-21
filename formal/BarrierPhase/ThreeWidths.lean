import BarrierPhase.Sensitivity

/-! Three ordered widths give an explicit two-sided sensitivity estimate. -/

noncomputable section

namespace BarrierPhase.WidthFlow

open Real Filter Topology Set

def gain (C a v w : ℝ) : ℝ :=
  C * (v + a) / (v ^ 2 * a ^ 2) - C * (w + a) / (w ^ 2 * a ^ 2)

theorem gain_pos {C a v w : ℝ} (hC : 0 < C) (ha : 0 < a) (hv : 0 < v)
    (hvw : v < w) : 0 < gain C a v w := by
  have hw := hv.trans hvw
  unfold gain
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_pos (sub_pos.mpr hvw)
    (show 0 < C * a^2 * (v*w + a*(w+v)) by positivity)
  linarith only [h]

theorem gap_slope {C t : ℝ} {U V W : ℝ → ℝ}
    (ha : 0 < U t) (hv : U t < V t) (hw : V t < W t)
    (dv : HasDerivAt (V - U) (C / U t ^ 2 - C / V t ^ 2) t)
    (dw : HasDerivAt (W - U) (C / U t ^ 2 - C / W t ^ 2) t) :
    HasDerivAt (fun u ↦ (V u - U u) / (W u - U u))
      (gain C (U t) (V t) (W t) * ((V t - U t) / (W t - U t))) t := by
  have hd := (sub_pos.mpr (hv.trans hw)).ne'
  have hv₀ := ha.trans hv
  have hw₀ := hv₀.trans hw
  convert dv.div dw hd using 1
  simp only [Pi.sub_apply, gain]
  field_simp
  ring

theorem three_widths {t C c a : ℝ} {U V W h : ℝ → ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (walls : ∀ u ∈ Ici t, 0 < U u ∧ U u < V u ∧ V u < W u ∧ c ≤ U u / W u)
    (dv : ∀ u ∈ Ici t, HasDerivAt (V - U) (C / U u ^ 2 - C / V u ^ 2) u)
    (dw : ∀ u ∈ Ici t, HasDerivAt (W - U) (C / U u ^ 2 - C / W u ^ 2) u)
    (dh : ∀ u ∈ Ici t, HasDerivAt h (2 * C / V u ^ 3 - 2 * C / W u ^ 3) u)
    (hstart : h t = 0) (hend : Tendsto h atTop (𝓝 a))
    (close : Tendsto (fun u ↦ (V u - U u) / (W u - U u)) atTop (𝓝 1)) :
    (1 + c / 4) * (-log ((V t - U t) / (W t - U t))) - 10 / c^2 ≤ a ∧
      a ≤ 2 * (-log ((V t - U t) / (W t - U t))) := by
  refine sensitivity_growth (t := t) (b := fun u ↦ (V u - U u) / (W u - U u))
    hc hstart hend close ?_
  intro u hu
  obtain ⟨hU, hV, hW, hlow⟩ := walls u hu
  have hv := hU.trans hV
  have hw := hv.trans hW
  refine ⟨div_pos (sub_pos.mpr hV) (sub_pos.mpr (hV.trans hW)),
    U u / W u, V u / W u, gain C (U u) (V u) (W u), hlow,
    div_le_div_of_nonneg_right hV.le hw.le, (div_le_one hw).mpr hW.le,
    ?_, (gain_pos hC hU hv hW).le, gap_slope hU hV hW (dv u hu) (dw u hu), ?_⟩
  · rw [← sub_div]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hV).le
      (sub_pos.mpr (hV.trans hW)) (sub_le_self _ hU.le)
  · rw [gain, ← variation hU hv hw]
    exact dh u hu

end BarrierPhase.WidthFlow
