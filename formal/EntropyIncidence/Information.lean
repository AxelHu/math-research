import EntropyIncidence.Slope

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {p : ι → ℝ} {w : ι → κ → ℝ} {q : ℝ}

/-- Difference of row and column log masses. Values on null cells are immaterial. -/
def info (w : ι → κ → ℝ) (i : ι) (j : κ) := log (rows w i) - log (cols w j)

theorem Law.power_eq (hp : Law p) (q : ℝ) :
    powerSum q p = exp ((1-q)*renyi q p) := by
  by_cases h : q = 1
  · simp [h, powerSum, hp.sum]
  rw [renyi, if_neg h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)), exp_log (hp.powerSum_pos q)]

theorem slope_offset (q a b s : ℝ) :
    exp ((1-q)*a) * slope q (b-a-s) = encode q (b + -s) - encode q a := by
  have h := shift q (b-a-s) a
  have h0 := shift q 0 a
  rw [show b-a-s+a = b + -s by ring] at h
  rw [zero_add] at h0
  unfold slope
  rw [mul_sub]
  linarith only [h, h0]

theorem info_offset (w : ι → κ → ℝ) (q s : ℝ) (i : ι) (j : κ) :
    w i j * tilt q (rows w i) * slope q (info w i j - s) =
      w i j * encode q (-log (cols w j) + -s) -
        w i j * encode q (-log (rows w i)) := by
  have hi : info w i j = -log (cols w j) - -log (rows w i) := by unfold info; ring
  rw [hi, mul_assoc, tilt, slope_offset, mul_sub]

theorem Joint.slope_identity (h : Joint w) (q s : ℝ) :
    (∑ i, ∑ j, w i j * tilt q (rows w i) * slope q (info w i j - s)) =
      powerSum q (rows w) * slope q (renyi q (cols w) - renyi q (rows w) - s) := by
  simp only [info_offset, Finset.sum_sub_distrib]
  rw [h.rowLaw.power_eq, slope_offset, h.colLaw.encode_add, h.rowLaw.encode_renyi]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

theorem Joint.info_lower (h : Joint w) (hq : q ≤ 1) (s : ℝ) :
    powerSum q (rows w) * (renyi q (cols w) - renyi q (rows w) - s) ≤
      ∑ i, ∑ j, w i j * tilt q (rows w i) * slope q (info w i j - s) := by
  rw [h.slope_identity]
  exact mul_le_mul_of_nonneg_left (slope_lower hq _) (h.rowLaw.powerSum_pos q).le

theorem Joint.row_pos (h : Joint w) {i : ι} {j : κ} (hp : 0 < w i j) :
    0 < rows w i := hp.trans_le
  (Finset.single_le_sum (f := w i) (fun k _ => h.nonneg i k) (Finset.mem_univ j))

theorem Joint.cell_le (h : Joint w) (i : ι) (j : κ) : w i j ≤ cols w j :=
  Finset.single_le_sum (f := fun a => w a j) (fun k _ => h.nonneg k j) (Finset.mem_univ i)

end EntropyIncidence
