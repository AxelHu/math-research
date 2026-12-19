import EntropyIncidence.Shannon

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {x y a b : ℝ} {p : ι → ℝ}

theorem Law.le_one (hp : Law p) (i : ι) : p i ≤ 1 :=
  (Finset.single_le_sum (f := p) (fun j _ => hp.nonneg j) (Finset.mem_univ i)).trans hp.sum.le

/-- The submass may overlap the rest of the distribution. -/
theorem submass_log (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hx' : x ≤ a*b) :
    x*(-log b) + x - a*y ≤ y*(-log y) := by
  have hy' : 0 ≤ y := hx.trans hxy
  have hpos := neg_nonneg.mpr (log_nonpos hy' hy)
  rcases eq_or_lt_of_le hx with he|hx
  · rw [← he, zero_mul, zero_add, zero_sub]
    exact (neg_nonpos.mpr (mul_nonneg ha.le hy')).trans (mul_nonneg hy' hpos)
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mul_pos ha
    (hx.trans_le hxy)) hx)) hx.le
  rw [log_div (mul_pos ha (hx.trans_le hxy)).ne' hx.ne',
    log_mul ha.ne' (hx.trans_le hxy).ne', mul_sub x (a*y/x), mul_div_cancel₀ _ hx.ne'] at h
  have h' := log_le_log hx hx'
  rw [log_mul ha.ne' hb.ne'] at h'
  apply le_trans _ (mul_le_mul_of_nonneg_right hxy hpos)
  linarith only [h, mul_le_mul_of_nonneg_left h' hx.le]

theorem Law.minorant (hp : Law p) {w : ι → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = a) (hl : ∀ i, w i ≤ p i)
    (hu : ∀ i, w i ≤ a*b) : a*(-log b) ≤ shannon p := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    submass_log (hw i) (hl i) (hp.le_one i) ha hb (hu i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hp.sum, hs, mul_one, add_sub_cancel_right] at h
  exact h

theorem Law.low_minorant (hp : Law p) {w : ι → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = a) (hl : ∀ i, w i ≤ p i)
    (hu : ∀ i, w i ≤ a*b) {q : ℝ} (hq : q ≤ 1) : a*(-log b) ≤ renyi q p :=
  (hp.minorant ha hb hw hs hl hu).trans (hp.shannon_lower hq)

end EntropyIncidence
