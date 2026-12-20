import WeightedSpectrum.FourStrong

/-! A lower certificate from two possibly overlapping codes, valid
simultaneously at every original length by repartition. -/

noncomputable section
namespace WeightedSpectrum.Four.Code
open Affine (shannon duration divergence score)
variable {S : System} {p : Law} {N : ℕ} (B C : Code S p N)

def meanTime : ℝ := 3/8 * B.time + 5/8 * C.time
def meanCost : ℝ := 3/8 * B.cost + 5/8 * C.cost

theorem all_lengths (hN : 0 < N) {E U : ℝ}
    (hb : 0 < B.digits.card) (hc : 0 < C.digits.card)
    (hb' : E ≤ Real.log B.digits.card) (hc' : E ≤ Real.log C.digits.card)
    (ht : 0 < B.meanTime C) (he : B.meanTime C ≤ E) (hu : B.meanCost C ≤ U)
    {n : ℕ} (hn : 0 < n) :
    1 - (1/16) * (U-E) / B.meanTime C ≤ S.strong p n := by
  let b := B.batch n hb
  let c := C.batch n hc
  let q := b.mixed c
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have htime : duration (S.products n) q = n * B.meanTime C / N := by
    rw [duration, Batch.mixed_sum, B.batch_time, C.batch_time, meanTime]
    ring
  have hentropy : n * E / N ≤ shannon (S.products n) q := by
    refine le_trans ?_ (b.mixed_entropy c hN)
    dsimp only [b,c]
    rw [B.batch_card, C.batch_card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    refine div_le_div_of_nonneg_right ?_ hN'.le
    linarith only [mul_le_mul_of_nonneg_left hb' hn'.le, mul_le_mul_of_nonneg_left hc' hn'.le]
  have hkl : divergence (S.products n) q (S.reference p n) ≤ n * (U-E) / N := by
    rw [Batch.mixed_divergence, mul_sub, sub_div]
    refine sub_le_sub (div_le_div_of_nonneg_right ?_ hN'.le) hentropy
    unfold meanCost at hu
    linarith only [B.batch_cost n hb, C.batch_cost n hc, mul_le_mul_of_nonneg_left hu hn'.le]
  have hsat : duration (S.products n) q ≤ shannon (S.products n) q := by
    rw [htime]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hn'.le) hN'.le).trans hentropy
  have hpos : 0 < duration (S.products n) q := by rw [htime]; positivity
  refine le_trans ?_ ((S.strong_maximum p hn).2
    (S.to_values p (b.mixed_nonneg c) (b.mixed_total c hN)))
  change _ ≤ score (S.products n) q _
  rw [score, min_eq_left ((one_le_div hpos).mpr hsat)]
  refine sub_le_sub_left ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkl (show (0:ℝ) ≤ 1/16 by norm_num)) hpos.le).trans_eq ?_) _
  rw [htime]
  field_simp

end WeightedSpectrum.Four.Code
