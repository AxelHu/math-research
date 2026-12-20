import BooleanMixing.Derivative

/-! Two witnesses of opposite sign inside each open gap. -/

noncomputable section
namespace BooleanMixing.Spectrum

open Set

variable (S : Spectrum)

theorem left_estimate {n : ℕ} {x m : ℝ}
    (ha : S.pole n < x) (hm : x < m) (hb : m < S.pole (n+1)) :
    S.series x ≤ S.pole (n+1) / (S.pole (n+1) - m) + S.term n x := by
  let C := S.pole (n+1) / (S.pole (n+1) - m)
  have hp : 0 < C := div_pos (S.pos _) (sub_pos.mpr hb)
  have hm' := (S.pos n).trans (ha.trans hm)
  have hle (i : ℕ) : 0 ≤ C * S.weight i - S.term i x := by
    apply sub_nonneg.mpr
    have hw := S.positive i
    rcases le_or_gt i n with h | h
    · have ht := (S.ordered.monotone h).trans_lt ha
      exact le_trans (div_nonpos_of_nonneg_of_nonpos (mul_pos hw (S.pos i)).le
        (sub_nonpos.mpr ht.le)) (mul_pos hp hw).le
    · have hi := S.ordered.monotone (show n+1 ≤ i from h)
      have hx := (hm.trans hb).trans_le hi
      have he : S.pole i / (S.pole i - x) ≤ C := by
        apply (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hb)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hi hm'.le,
          mul_le_mul_of_nonneg_left hm.le (S.pos (n+1)).le]
      rw [term, mul_div_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left he hw.le
  have hs := (S.mass.mul_left C).sub (S.real_summable x).hasSum
  have h := hs.summable.le_tsum n (fun i _ => hle i)
  rw [hs.tsum_eq, mul_one] at h
  change (∑' i, S.term i x) ≤ C + S.term n x
  linarith only [h, mul_pos hp (S.positive n)]

theorem right_estimate {n : ℕ} {x m : ℝ}
    (ha : S.pole n < m) (hm : m < x) (hb : x < S.pole (n+1)) :
    S.term (n+1) x - S.pole n / (m - S.pole n) ≤ S.series x := by
  let C := S.pole n / (m - S.pole n)
  have hp : 0 < C := div_pos (S.pos _) (sub_pos.mpr ha)
  have hm' := (S.pos n).trans ha
  have hle (i : ℕ) : 0 ≤ S.term i x + C * S.weight i := by
    have hw := S.positive i
    rcases le_or_gt i n with h | h
    · have hi := S.ordered.monotone h
      have hx := hi.trans_lt (ha.trans hm)
      have he : S.pole i / (x - S.pole i) ≤ C := by
        apply (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr ha)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hi hm'.le,
          mul_le_mul_of_nonneg_left hm.le (S.pos n).le]
      rw [term, ← neg_sub x, div_neg_eq_neg_div, mul_div_assoc, mul_comm C]
      linarith only [mul_le_mul_of_nonneg_left he hw.le]
    · have ht := hb.trans_le (S.ordered.monotone (show n+1 ≤ i from h))
      exact add_nonneg (div_pos (mul_pos hw (S.pos i)) (sub_pos.mpr ht)).le
        (mul_pos hp hw).le
  have hs := (S.real_summable x).hasSum.add (S.mass.mul_left C)
  have h := hs.summable.le_tsum (n+1) (fun i _ => hle i)
  rw [hs.tsum_eq, mul_one] at h
  change S.term (n+1) x - C ≤ ∑' i, S.term i x
  linarith only [h, mul_pos hp (S.positive (n+1))]

theorem negative_witness {n : ℕ} {m : ℝ} (hm : m ∈ S.gap n) :
    ∃ x, S.pole n < x ∧ x < m ∧ S.series x < 0 := by
  let C := S.pole (n+1) / (S.pole (n+1) - m)
  have hp : 0 < C := div_pos (S.pos _) (sub_pos.mpr hm.2)
  have hw := mul_pos (S.positive n) (S.pos n)
  obtain ⟨r, hr, hr'⟩ := exists_between
    (lt_min (sub_pos.mpr hm.1) (div_pos hw hp))
  have h1 := (lt_min_iff.mp hr').1
  have h2 := (lt_min_iff.mp hr').2
  have hx : S.pole n + r < m := by linarith only [h1]
  have hy : S.pole n < S.pole n + r := by linarith only [hr]
  refine ⟨_, hy, hx, (S.left_estimate hy hx hm.2).trans_lt ?_⟩
  have hh : C < S.weight n * S.pole n / r := by
    rw [lt_div_iff₀ hr, mul_comm]
    exact (lt_div_iff₀ hp).mp h2
  rw [term, show S.pole n - (S.pole n + r) = -r by ring, div_neg_eq_neg_div]
  change C + -(S.weight n * S.pole n / r) < 0
  linarith only [hh]

theorem positive_witness {n : ℕ} {m : ℝ} (hm : m ∈ S.gap n) :
    ∃ x, m < x ∧ x < S.pole (n+1) ∧ 0 < S.series x := by
  let C := S.pole n / (m - S.pole n)
  have hp : 0 < C := div_pos (S.pos _) (sub_pos.mpr hm.1)
  have hw := mul_pos (S.positive (n+1)) (S.pos (n+1))
  obtain ⟨r, hr, hr'⟩ := exists_between
    (lt_min (sub_pos.mpr hm.2) (div_pos hw hp))
  have h1 := (lt_min_iff.mp hr').1
  have h2 := (lt_min_iff.mp hr').2
  have hx : m < S.pole (n+1) - r := by linarith only [h1]
  have hy : S.pole (n+1) - r < S.pole (n+1) := by linarith only [hr]
  refine ⟨_, hx, hy, lt_of_lt_of_le ?_ (S.right_estimate hm.1 hx hy)⟩
  rw [term, sub_sub_cancel]
  apply sub_pos.mpr
  rw [lt_div_iff₀ hr, mul_comm]
  exact (lt_div_iff₀ hp).mp h2

end BooleanMixing.Spectrum
