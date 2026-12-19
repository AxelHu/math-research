import PeakCoeff.Escape.Crossing

/-! For fixed phase just beyond the endpoint, comparison eventually
favors the shorter period. At the endpoint the inequality is reversed. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Set Filter Topology

variable {s : ℕ} (hs : 3≤s)
include hs

theorem right_sign {δ : ℝ} (hd : threshold s<δ) (hπ : δ≤π) :
    ∀ᶠ r : ℕ in atTop, 0<compareAt s r δ := by
  have hp : 0<reward s δ 0 := by
    rw [unshifted hs]
    exact neg_pos.mpr (negative_balance hs hd hπ)
  have hz : Tendsto (fun r : ℕ => 2*rate s*((r:ℝ)+2)*fixed s r) atTop (𝓝 0) := by
    have h := ((vanishing_scaled hs).add ((vanishing_fixed hs).const_mul 2)).const_mul (2*rate s)
    simp only [mul_zero,add_zero] at h
    refine h.congr fun r => ?_
    ring
  have hn := ((vanishing_scaled hs).const_mul (2*rate s)).comp (tendsto_add_atTop_nat 2)
  simp only [mul_zero] at hn
  filter_upwards [eventually_gt_atTop 0,hz.eventually_lt_const hp,
    hn.eventually_lt_const hp] with r hr ha hb
  change 2*rate s*((↑(r+2:ℕ):ℝ)*fixed s (r+2)) < reward s δ 0 at hb
  have h₁ := (abs_le.mp (return_lipschitz hs δ (fixed s r) 0)).1
  have h₂ := (abs_le.mp (return_lipschitz hs δ (fixed s (r+2)) 0)).2
  rw [sub_zero,abs_of_pos (fixed_positive hs hr)] at h₁
  have hq := fixed_positive hs (show 0<r+2 by omega)
  rw [sub_zero,abs_of_pos hq] at h₂
  have hw := rate_pos hs
  unfold compareAt
  push_cast at hb ⊢
  linarith only [ha,hb,mul_pos hw hq,
    mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ)≤(r:ℝ)+2),
    mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ)≤r)]

theorem critical_arc :
    ∀ᶠ r : ℕ in atTop, argument s (threshold s) (fixed s r)∈smallArc s := by
  have hv := (((vanishing_fixed hs).div_const (s:ℝ)).const_sub (threshold s+middle s))
  rw [zero_div,sub_zero] at hv
  exact hv.eventually_mem (isOpen_Ioo.mem_nhds (center_mem hs))

theorem root {δ : ℝ} (hd : threshold s<δ) (hπ : δ≤π) :
    ∀ᶠ r : ℕ in atTop, Odd r →
      ∃ ω∈Ioo (threshold s) δ, pure s ω r=pure s ω (r+2) := by
  filter_upwards [critical_arc hs,right_sign hs hd hπ] with r hx hy hr
  obtain ⟨ω,hω,he⟩ := intermediate_value_Ioo hd.le (continuous_compare hs hr).continuousOn
    (show (0:ℝ)∈Ioo _ _ from ⟨critical_sign hs hr.pos hx,hy⟩)
  refine ⟨ω,hω,?_⟩
  have h : (0:ℝ)<r := by exact_mod_cast hr.pos
  rw [pure,pure,div_eq_div_iff h.ne' (by positivity)]
  unfold compareAt at he
  linarith only [he]

end PeakEscape
