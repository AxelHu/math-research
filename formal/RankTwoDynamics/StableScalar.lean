import RankTwoDynamics.TopPair

/-! Scalar inequalities relating the distances to the deficits in the
rank-two tail and one-step estimates. -/

noncomputable section

namespace LinearRate.RankTwo

theorem pairPrice_sq {r a b : ℝ} (hs : a+b ≤ r) :
    pairPrice r a b ^ 2 ≤ defect r a b := by
  unfold pairPrice defect
  rcases le_total a (r/2) with ha | ha
  · rw [min_eq_left ha]
    rcases le_total b (r/2) with hb | hb
    · rw [min_eq_left hb]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right hb]
    linarith only [sq_nonneg (r-a-b), sq_nonneg (r-2*b)]
  rw [min_eq_right ha, min_eq_left (show b ≤ r/2 by linarith only [hs, ha])]
  linarith only [sq_nonneg (r-a-b), sq_nonneg (r-2*a)]

theorem stable_scalar {r a b p T : ℝ} (hb : 0 ≤ b) (ho : b ≤ a) (hs : a+b ≤ r)
    (hp : r^2 - a^2 - b*(r-a) ≤ p) (ht : 0 ≤ T) (hr : T ≤ r) (hc : T ≤ 2*(r-a)) :
    T^2 + r * chainOrPair r a b ≤ 2*p := by
  have hr' := ht.trans hr
  have hcap : b ≤ r/2 := by linarith only [ho, hs]
  have hl : 0 ≤ r-a := by linarith only [hb, hs]
  have hD := min_le_right (r-a) (pairPrice r a b)
  change chainOrPair r a b ≤ _ at hD
  unfold pairPrice at hD
  rw [min_eq_left hcap] at hD
  rcases le_total a (r/2) with ha | ha
  · rw [min_eq_left ha] at hD
    have h0 := pow_le_pow_left₀ ht hr 2
    have h1 := mul_le_mul_of_nonneg_left hD hr'
    have h2 := mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ r-2*a by linarith only [ha])
    linarith only [h0, h1, h2, hp]
  rw [min_eq_right ha] at hD
  have h0 := pow_le_pow_left₀ ht hc 2
  have h1 := mul_le_mul_of_nonneg_left hD hl
  have h2 : chainOrPair r a b ≤ r-a := min_le_left _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha)
  have h4 := mul_nonneg hl (sub_nonneg.mpr ha)
  linarith only [h0, h1, h3, h4, hp]

theorem stable_root {r p T d : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hrp : p ≤ r^2)
    (htr : T ≤ r) (hd : 0 ≤ d) (hs : T^2 + r*d ≤ 2*p) :
    (Real.sqrt 2 - 1)*d ≤ Real.sqrt (2*p) - T := by
  let u := Real.sqrt (2*p)
  let v := Real.sqrt 2
  have hu : u^2 = 2*p := Real.sq_sqrt (by positivity)
  have hv : v^2 = 2 := Real.sq_sqrt (by norm_num)
  have hv' : 0 ≤ v := Real.sqrt_nonneg _
  have htu : T ≤ u := compare_square (Real.sqrt_nonneg _)
    (by linarith only [hu, hs, mul_nonneg hr.le hd])
  have huv : u ≤ v*r := by
    apply compare_square (mul_nonneg hv' hr.le)
    rw [hu, mul_pow, hv]
    linarith only [hrp]
  have hpos : 0 < (v+1)*r := by positivity
  apply le_of_mul_le_mul_left _ hpos
  change (v + 1)*r*((v - 1)*d) ≤ (v + 1)*r*(u-T)
  have hh := mul_le_mul_of_nonneg_right (add_le_add huv htr) (sub_nonneg.mpr htu)
  have he : (v + 1)*r*((v - 1)*d) = r*d := by
    linarith only [congrArg (fun x => x * r * d) hv]
  rw [he]
  linarith only [hh, hs, hu]

end LinearRate.RankTwo
