import EntropyIncidence.Information

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {q x s r : ℝ}

def excess (q v : ℝ) := max (slope q v) 0

def lowMass (w : ι → κ → ℝ) (s r : ℝ) (i : ι) (j : κ) :=
  if info w i j - s ≤ -r then w i j else 0

def highMass (w : ι → κ → ℝ) (U : Finset κ) (s : ℝ) (i : ι) (j : κ) :=
  if j ∈ U ∧ s < info w i j then w i j else 0

def penalty (q r : ℝ) := r * exp ((1-q)*(-r))

theorem tilt_ge_one {p : ι → ℝ} (hq : q ≤ 1) (hp : Law p) (i : ι) : 1 ≤ tilt q (p i) :=
  one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hq)
    (neg_nonneg.mpr (log_nonpos (hp.nonneg i) (hp.le_one i))))

theorem Joint.low_cost (h : Joint w) (hq : q ≤ 1) (hr : 0 ≤ r)
    (s : ℝ) (i : ι) (j : κ) :
    w i j * tilt q (rows w i) * slope q (info w i j - s) +
        penalty q r * lowMass w s r i j ≤
      w i j * tilt q (rows w i) * excess q (info w i j - s) := by
  have h1 := tilt_ge_one hq h.rowLaw i
  have hm := h.nonneg i j
  have hn := mul_nonneg hm (zero_le_one.trans h1)
  unfold lowMass
  split
  next hlo =>
    have hs := ((slope_strict q).monotone hlo).trans (slope_upper hq (-r))
    have ht := mul_le_mul_of_nonneg_left hs hn
    have hu := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm h1)
      (mul_nonneg hr (exp_pos ((1-q)*(-r))).le)
    refine le_trans ?_ (mul_nonneg hn (show 0 ≤ excess q (info w i j - s) from le_max_right _ _))
    unfold penalty
    linarith only [ht, hu]
  rw [mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hn

theorem Joint.high_cost (h : Joint w) (hq : 0 ≤ q) (hq' : q ≤ 1) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (U : Finset κ) (i : ι) (j : κ) :
    w i j * tilt q (rows w i) * excess q (info w i j - s) ≤
      w i j * tilt q (rows w i) * exp (info w i j - (if j ∈ U then s+x else s)) +
        x * tilt q (cols w j) * highMass w U s i j := by
  have hw := h.nonneg i j
  have hn := mul_nonneg hw (show 0 ≤ tilt q (rows w i) from (exp_pos _).le)
  by_cases he : j ∈ U ∧ s < info w i j
  · rw [if_pos he.1, highMass, if_pos he]
    have hb : tilt q (rows w i) * exp ((1-q)*(info w i j-s)) ≤ tilt q (cols w j) := by
      unfold tilt info
      rw [← exp_add, exp_le_exp]
      linarith only [mul_nonneg (sub_nonneg.mpr hq') hs]
    have ht : excess q (info w i j-s) ≤
        exp (info w i j-s-x) + x*exp ((1-q)*(info w i j-s)) :=
      max_le (algebraic_tail hq hq' _ _) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left ht hn)
    rw [mul_add, sub_sub]
    exact add_le_add le_rfl (by
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hx hw)])
  rw [highMass, if_neg he, mul_zero, add_zero]
  apply mul_le_mul_of_nonneg_left _ hn
  apply max_le _ (exp_pos _).le
  split
  next hj =>
    have hh := not_lt.mp fun hlt => he ⟨hj, hlt⟩
    apply le_trans _ (exp_pos _).le
    simpa [slope] using (slope_strict q).monotone (sub_nonpos.mpr hh)
  linarith only [slope_cap hq (info w i j - s)]

end EntropyIncidence
