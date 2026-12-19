import LinearRate.Cuts

/-! Two affine minorants of the cost at a cut. All estimates are
polynomial after setting x = sqrt (2a) on each half interval. -/

noncomputable section

namespace LinearRate

def peak (a : ℝ) : ℝ := endpointFloor a - a^2

def clipped (a : ℝ) : ℝ := min a (1-a)

def premium (a : ℝ) : ℝ := a^2 + peak (clipped a)

def both (a b : ℝ) : ℝ := premium a + premium b - (a-b)^2 / 2

def lineOne (s : ℝ) : ℝ := s/2 - 1/24
def lineTwo (s : ℝ) : ℝ := 5*s/8 - 53/384

theorem premium_bound {a c : ℝ} (h : endpointFloor a ≤ c)
    (h' : endpointFloor (1-a) ≤ c+1-2*a) : premium a ≤ c := by
  unfold premium peak clipped
  rcases le_total a (1-a) with h0 | h0
  · rw [min_eq_left h0]
    linarith only [h]
  rw [min_eq_right h0]
  linarith only [h']

theorem clipped_le (a : ℝ) : clipped a ≤ 1/2 := by
  unfold clipped
  rcases le_total a (1-a) with h | h
  · rw [min_eq_left h]
    linarith only [h]
  rw [min_eq_right h]
  linarith only [h]

theorem peak_root {a : ℝ} (h : 0 ≤ a) :
    peak a = (Real.sqrt (2*a))^3 / 3 - (Real.sqrt (2*a))^4 / 4 := by
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ 2*a)
  rw [show (Real.sqrt (2*a))^4 = ((Real.sqrt (2*a))^2)^2 by ring,
    pow_succ (Real.sqrt (2*a)) 2, h2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    peak, endpointFloor]
  ring

theorem peak_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 1/2) :
    peak a ≤ peak b := by
  have hb' := ha.trans h
  rw [peak_root ha, peak_root hb']
  let x := Real.sqrt (2*a)
  let y := Real.sqrt (2*b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith only [h])
  have hy1 : y ≤ 1 := by
    have hh := Real.sqrt_le_sqrt (by linarith only [hb] : 2*b ≤ 1)
    rw [Real.sqrt_one] at hh
    exact hh
  have hx1 := hxy.trans hy1
  have hh : 0 ≤ 4*(x^2+x*y+y^2) - 3*(x^3+x^2*y+x*y^2+y^3) := by
    linarith only [sq_nonneg (y-x), mul_le_mul_of_nonneg_right hx1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hy1 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hx1 (mul_nonneg hx hy),
      mul_le_mul_of_nonneg_right hy1 (mul_nonneg hx hy)]
  change x^3/3 - x^4/4 ≤ y^3/3 - y^4/4
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hh]

theorem clipped_peak_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ peak (clipped b) := by
  have h0 : peak 0 = 0 := by simp [peak, endpointFloor]
  exact h0.ge.trans (peak_mono le_rfl (le_min hb (sub_nonneg.mpr hb')) (clipped_le b))

theorem high_lines {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    max (lineOne s) (lineTwo s) ≤ s^2/2 + peak (1-s) := by
  let y := Real.sqrt (2*(1-s))
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h2 : y^2 = 2*(1-s) := Real.sq_sqrt (by linarith only [hs'])
  have hy1 : y ≤ 1 := by nlinarith only [hs, h2, hy]
  have hh : s = 1 - y^2/2 := by linarith only [h2]
  rw [peak_root (sub_nonneg.mpr hs')]
  change max (lineOne s) (lineTwo s) ≤ s^2/2 + (y^3/3 - y^4/4)
  rw [hh, lineOne, lineTwo]
  apply max_le
  · have h0 := mul_nonneg (pow_nonneg (sub_nonneg.mpr hy1) 3) (by positivity : 0 ≤ 1+3*y)
    linarith only [h0]
  have hp : 0 ≤ 5+20*y-12*y^2 := by
    linarith only [hy, mul_le_mul_of_nonneg_right hy1 hy]
  linarith only [mul_nonneg (sq_nonneg (2*y-1)) hp]

theorem low_lines {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1/2) (hb' : b ≤ 1/2)
    (hs : a+b ≤ 2/3) : max (lineOne (a+b)) (lineTwo (a+b)) ≤ both a b := by
  have hline : lineTwo (a+b) ≤ lineOne (a+b) := by
    unfold lineOne lineTwo
    linarith only [hs]
  rw [max_eq_left hline, both, premium, premium, clipped, clipped,
    min_eq_left (show a ≤ 1-a by linarith only [ha']),
    min_eq_left (show b ≤ 1-b by linarith only [hb']), peak_root ha, peak_root hb]
  let x := Real.sqrt (2*a)
  let y := Real.sqrt (2*b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2 = 2*a := Real.sq_sqrt (by positivity)
  have hy2 : y^2 = 2*b := Real.sq_sqrt (by positivity)
  have hx1 : x ≤ 1 := by nlinarith only [hx2, ha', hx]
  have hy1 : y ≤ 1 := by nlinarith only [hy2, hb', hy]
  have hu : 0 ≤ 2*(x+y)+1-3*(x-y)^2 := by
    rcases le_total x y with h | h
    · have hh : 0 ≤ 1-(y-x) := by linarith only [hy1, hx]
      linarith only [mul_nonneg hh (by linarith only [h] : 0 ≤ 1+3*(y-x)), hx]
    have hh : 0 ≤ 1-(x-y) := by linarith only [hx1, hy]
    linarith only [mul_nonneg hh (by linarith only [h] : 0 ≤ 1+3*(x-y)), hy]
  change lineOne (a+b) ≤ a^2 + (x^3/3 - x^4/4) + (b^2 + (y^3/3 - y^4/4)) - (a-b)^2/2
  rw [lineOne, show a = x^2/2 by linarith only [hx2], show b = y^2/2 by linarith only [hy2]]
  linarith only [mul_nonneg (sq_nonneg (x+y-1)) hu]

theorem ordered_lines {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1)
    (h : b ≤ a) : max (lineOne (a+b)) (lineTwo (a+b)) ≤ both a b := by
  rcases le_total (1-(a+b)) a with hu | hu
  · have hs' : 1/2 ≤ a+b := by linarith only [hb, hu]
    have hc : 1-(a+b) ≤ clipped a := le_min hu (by linarith only [hb])
    have hp := peak_mono (sub_nonneg.mpr hs) hc (clipped_le a)
    have hq := clipped_peak_nonneg hb (by linarith only [ha, hs])
    refine (high_lines hs' hs).trans ?_
    unfold both premium
    linarith only [hp, hq]
  exact low_lines ha hb (by linarith only [hu, hb]) (by linarith only [h, hu, hb])
    (by linarith only [hu, h])

theorem both_lines {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    max (lineOne (a+b)) (lineTwo (a+b)) ≤ both a b := by
  rcases le_total b a with h | h
  · exact ordered_lines ha hb hs h
  rw [add_comm, show both a b = both b a by unfold both; ring]
  exact ordered_lines hb ha (by rw [add_comm]; exact hs) h

end LinearRate
