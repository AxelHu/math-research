import EntropyIncidence.Component
import EntropyIncidence.Atom

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {a b q Q L : ℝ} {p w : ι → ℝ}

theorem encode_lower (hq : 1 < q) (hL : 0 ≤ L) :
    L/(1+(q-1)*L) ≤ encode q L - encode q 0 := by
  have hu := sub_pos.mpr hq
  have hz := mul_nonneg hu.le hL
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp ((q-1)*L))
    (exp_pos (-((q-1)*L))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at ht
  simp only [encode, if_neg hq.ne', mul_zero, exp_zero, ← sub_div]
  rw [le_div_iff_of_neg (sub_neg.mpr hq), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [show (1-q)*L = -((q-1)*L) by ring]
  linarith only [ht]

theorem encode_upper (hq : 1 < q) (x : ℝ) :
    encode q x - encode q 0 ≤ x := by
  simp only [encode, if_neg hq.ne', mul_zero, exp_zero, ← sub_div]
  rw [div_le_iff_of_neg (sub_neg.mpr hq)]
  linarith only [add_one_le_exp ((1-q)*x)]

/-- Uniform lower bound for a group occupying mass a with all conditional
probabilities bounded by b. The other mass may fall in the same cells. -/
theorem Law.high_minorant (hp : Law p) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = a) (hl : ∀ i, w i ≤ p i)
    (hu : ∀ i, w i ≤ a*b) (hq : 1 < q) :
    a * (-log b)/(1+(q-1)*(-log b)) ≤ renyi q p := by
  have hL := neg_nonneg.mpr (log_nonpos hb.le hb')
  have he := hp.component ha.le hw hs hl hu (zero_le_one.trans hq.le)
  rw [mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (encode_lower hq hL) ha.le)
  apply le_trans _ (encode_upper hq (renyi q p))
  linarith only [he]

theorem Law.window (hp : Law p) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = a) (hl : ∀ i, w i ≤ p i)
    (hu : ∀ i, w i ≤ a*b) (hq : q ≤ Q) :
    a * (-log b)/(1+max (Q-1) 0 * (-log b)) ≤ renyi q p := by
  have hL := neg_nonneg.mpr (log_nonpos hb.le hb')
  have hn := mul_nonneg ha.le hL
  rcases le_or_gt q 1 with hs'|hg
  · have hh : 1 ≤ 1 + max (Q-1) 0 * (-log b) :=
      le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) hL)
    exact (div_le_self hn hh).trans (hp.low_minorant ha hb hw hs hl hu hs')
  have h1 : 0 < 1 + (q-1) * (-log b) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hg.le) hL)
  refine le_trans ?_ (hp.high_minorant ha hb hb' hw hs hl hu hg)
  have ht : q-1 ≤ max (Q-1) 0 := le_trans (by linarith : q-1 ≤ Q-1) (le_max_left _ _)
  apply div_le_div_of_nonneg_left hn h1
  linarith only [mul_le_mul_of_nonneg_right ht hL]

end EntropyIncidence
