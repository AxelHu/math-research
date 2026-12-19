import LinearRate.Lines

/-! Exact certificates for four intervals of the normalized potential.
The two endpoints suffice because the target decrement is convex. -/

noncomputable section

namespace LinearRate

def risk (c s : ℝ) := s - 9*s/(3+Real.sqrt (c*s))^2

theorem risk_scale (c s : ℝ) : c * risk c s = bend (c*s) := by
  unfold risk bend
  ring

theorem risk_support {c s a : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    risk c s + slope (c*s) * (a-s) ≤ risk c a := by
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add, risk_scale, risk_scale]
  linarith only [bend_support (mul_nonneg hc.le ha) (mul_nonneg hc.le hs)]

theorem risk_endpoint {c x w m b : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hb : c*x ≤ w^2) (hf : (x-(m*x-b)) * (3+w)^2 ≤ 9*x) :
    risk c x ≤ m*x-b := by
  have hr : Real.sqrt (c*x) ≤ w := (Real.sqrt_le_iff).mpr ⟨hw, hb⟩
  have hden : (3+Real.sqrt (c*x))^2 ≤ (3+w)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2
  have h1 := (le_div_iff₀ (by positivity : 0 < (3+w)^2)).mpr hf
  have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 9*x) (by positivity) hden
  unfold risk
  linarith only [h1, h2]

theorem risk_chord {c s a b m q : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) (hl : a ≤ s) (hr : s ≤ b)
    (h1 : risk c a ≤ m*a-q) (h2 : risk c b ≤ m*b-q) :
    risk c s ≤ m*s-q := by
  have hs := ha.trans hl
  rcases le_total (slope (c*s)) m with h | h
  · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)
    linarith only [hh, risk_support hc hs ha, h1]
  have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr)
  linarith only [hh, risk_support hc hs (hs.trans hr), h2]

theorem risk_quarter {c : ℝ} (hc : c ≤ 5/3) : risk c (1/4) ≤ 1/2*(1/4)-1/24 :=
  risk_endpoint (w := 2/3) (by norm_num) (by norm_num)
    (by linarith only [hc]) (by norm_num)

theorem risk_three {c s : ℝ} (hc : 0 < c) (hc' : c ≤ 5/3)
    (hs : 1/4 ≤ s) (hs' : s ≤ 1/2) : risk c s ≤ lineOne s := by
  have h := risk_chord hc (by norm_num : (0:ℝ) ≤ 1/4) hs hs' (risk_quarter hc')
    (risk_endpoint (w := 11/12) (by norm_num) (by norm_num)
      (by linarith only [hc']) (by norm_num))
  unfold lineOne
  linarith only [h]

theorem risk_four {c s : ℝ} (hc : 0 < c) (hc' : c ≤ 10/7)
    (hs : 1/4 ≤ s) (hs' : s ≤ 7/10) : risk c s ≤ lineOne s := by
  have h := risk_chord hc (by norm_num : (0:ℝ) ≤ 1/4) hs hs'
    (risk_quarter (by linarith only [hc'] : c ≤ 5/3))
    (risk_endpoint (w := 1) (by norm_num) (by norm_num)
      (by linarith only [hc']) (by norm_num))
  unfold lineOne
  linarith only [h]

theorem risk_five {c s : ℝ} (hc : 0 < c) (hc' : c ≤ 4/3)
    (hs : 1/4 ≤ s) (hs' : s ≤ 1) : risk c s ≤ max (lineOne s) (lineTwo s) := by
  rcases le_total s (3/4) with h | h
  · apply le_max_of_le_left
    have hb := risk_chord hc (by norm_num : (0:ℝ) ≤ 1/4) hs h
      (risk_quarter (by linarith only [hc'] : c ≤ 5/3))
      (risk_endpoint (w := 1) (by norm_num) (by norm_num)
        (by linarith only [hc']) (by norm_num))
    unfold lineOne
    linarith only [hb]
  apply le_max_of_le_right
  have hb := risk_chord (m := 5/8) (q := 53/384) hc (by norm_num : (0:ℝ) ≤ 3/4) h hs'
    (risk_endpoint (w := 1) (by norm_num) (by norm_num)
      (by linarith only [hc']) (by norm_num))
    (risk_endpoint (w := 7/6) (by norm_num) (by norm_num)
      (by linarith only [hc']) (by norm_num))
  unfold lineTwo
  linarith only [hb]

end LinearRate
