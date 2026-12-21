import CutOverlaps.TestBits

/-! If δ is both a lower bound for the relative mass of the
less likely child and an upper bound for a false positive, then
β log₂(1/δ) ≥ 48 suffices at every node. No compact interval
argument for intermediate probabilities is necessary. -/

noncomputable section
namespace CutOverlaps.Decision

variable {m z r δ a c β I : ℝ}

theorem floor_compare (hz : 0 < z) (small : 2*z ≤ m)
    (hd : 0 < δ) (floor : δ*m ≤ z) :
    δ*m * bits δ ≤ 3*z*(bits z - bits m) := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) small
  have pos := mul_pos hd hm
  have a := Real.log_le_sub_one_of_pos (div_pos hz pos)
  rw [Real.log_div hz.ne' pos.ne',Real.log_mul hd.ne' hm.ne'] at a
  have b := mul_le_mul_of_nonneg_right a pos.le
  rw [sub_mul (z / (δ*m)) 1,div_mul_cancel₀ _ pos.ne',one_mul] at b
  have d : δ*m * bits δ ≤ δ*m * (bits z - bits m) + 2*z := by
    unfold bits
    have p := log_two_pos
    field_simp
    linarith only [b, pos,mul_le_mul_of_nonneg_left half_le_log hz.le]
  have g := half_gain hz small
  have l := mul_le_mul_of_nonneg_right floor (zero_le_one.trans g)
  linarith only [d,l,mul_le_mul_of_nonneg_left g hz.le]

theorem false_loss (hz : 0 < z) (small : 2*z ≤ m) (sum : z+r = m)
    (hd : 0 < δ) (floor : δ*m ≤ z)
    (hb : 0 < β) (scale : 48 ≤ β*bits δ) (bad : c ≤ δ*r) :
    16*c ≤ β*z*(bits z - bits m) := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) small
  have low := mul_le_mul_of_nonneg_left scale (mul_pos hd hm).le
  have high := mul_le_mul_of_nonneg_left (floor_compare hz small hd floor) hb.le
  have cr := bad.trans (mul_le_mul_of_nonneg_left (show r ≤ m by linarith only [hz,sum]) hd.le)
  linarith only [low,high,cr]

theorem split_gain (hz : 0 < z) (small : 2*z ≤ m) (hr : 0 ≤ r) (sum : z+r = m)
    (hd : 0 < δ) (floor : δ*m ≤ z) (hb : 0 < β) (scale : 48 ≤ β*bits δ)
    (good : β/2*z ≤ a) (bad : c ≤ δ*r)
    (improvement : a*(bits z - bits m - 1/2) - 2*c ≤ I) :
    z*(bits z - bits m) + r*(bits r - bits m) ≤ 24/β * I := by
  have h := half_gain hz small
  have first := mul_le_mul_of_nonneg_right good
    (show 0 ≤ bits z - bits m - 1/2 by linarith only [h])
  have second := mul_le_mul_of_nonneg_left h (mul_pos hb hz).le
  have third := false_loss hz small sum hd floor hb scale bad
  have fourth := mul_le_mul_of_nonneg_left (binary_price hz small hr sum) hb.le
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr (by linarith only [first,second,third,fourth,improvement])

end CutOverlaps.Decision
