import VerticalPrediction.Shell

/-!
# Discrepancy for a low rank Hankel approximation to a dyadic shell

A small mean square error between the moduli alone forces
q ≤ 3200 R². All constants are numerical.
-/

namespace VerticalPrediction

open Matrix
noncomputable section

variable {k J : ℕ} {z : ℂ}

def deviation (z : ℂ) (v : ℕ → ℂ) (j : ℕ) : ℝ :=
  (‖v j‖ - ‖phase z j - 1‖)^2

def close (J : ℕ) (z : ℂ) (v : ℕ → ℂ) :=
  68 * (∑ j ∈ Finset.range (2*J), deviation z v j) ≤ J

lemma square_gap {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    |a ^ 2 - b ^ 2| ≤ 1/4 + 17 * (b-a)^2 := by
  have h : a^2 ≤ 4 := by nlinarith
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (4*(b-a)-a/4)]
  · nlinarith [sq_nonneg (4*(b-a)+a/4), sq_nonneg (b-a)]

lemma close_row {v : ℕ → ℂ} (hc : close J z v) (r : Fin J) :
    (∑ s : Fin J, (1/4 + 17 * deviation z v (r.val+s.val))) ≤ (J:ℝ)/2 := by
  have hs : (∑ s : Fin J, deviation z v (r.val+s.val)) ≤
      ∑ j ∈ Finset.range (2*J), deviation z v j := by
    rw [Fin.sum_univ_eq_sum_range (fun s => deviation z v (r.val+s))]
    calc
      _ ≤ ∑ j ∈ Finset.range (r.val+J), deviation z v j := by
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold close at hc
  linarith

lemma square_discrepancy {v : ℕ → ℂ} (hz : z ^ (2 ^ (k+6)) = -1) (j : ℕ) :
    |‖phase z j - 1‖^2 - ‖v j‖^2| ≤ 1/4 + 17 * deviation z v j := by
  have hh : ‖phase z j - 1‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by rw [phase_unit hz, norm_one]; norm_num)
  exact square_gap (norm_nonneg _) hh

lemma close_energy {v : ℕ → ℂ} (hz : z ^ (2 ^ (k+6)) = -1) (hc : close J z v)
    (r : Fin J) : energy (hankel J v r) ≤ 5 * J := by
  calc
    _ ≤ ∑ s : Fin J, (4 + (1/4 + 17 * deviation z v (r.val+s.val))) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [hankel_apply]
      let j := r.val+s.val
      have hh : ‖phase z j - 1‖ ≤ 2 := by
        exact (norm_sub_le _ _).trans (by rw [phase_unit hz, norm_one]; norm_num)
      have hs := (abs_le.mp (square_discrepancy (v := v) hz j)).1
      change ‖v j‖ ^ 2 ≤ 4 + (1/4 + 17 * deviation z v j)
      nlinarith [norm_nonneg (phase z j - 1)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith [close_row hc r, Nat.cast_nonneg (α := ℝ) J]

lemma close_correlation {v : ℕ → ℂ} (hz : z ^ (2 ^ (k+6)) = -1)
    (hJ : 2 ^ (k+7) ∣ J) (hc : close J z v) :
    (J:ℝ)^2 / 2 ≤ ‖correlation (hankel J (phase z)) (hankel J v)‖ := by
  let A := hankel J (phase z)
  let U := hankel J (fun j => phase z j - 1)
  let V := hankel J v
  have he : ‖correlation A U‖ = (J:ℝ)^2 := by
    rw [show correlation A U = _ from shell_correlation hz hJ]
    simp [norm_pow]
  have hd : ‖correlation A U - correlation A V‖ ≤ (J:ℝ)^2 / 2 := by
    unfold correlation
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _r : Fin J, (J:ℝ)/2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => ?_).trans (close_row hc r))
        rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [A, U, V, hankel_apply]
        rw [phase_unit hz, one_mul]
        exact square_discrepancy hz _
      _ = _ := by simp; ring
  change _ ≤ ‖correlation A V‖
  linarith [(norm_sub_norm_le (correlation A U) (correlation A V))]

theorem denominator_bound {v : ℕ → ℂ} (hz : z ^ (2 ^ (k+6)) = -1) (hJ : 2 ^ (k+7) ∣ J)
    (hpos : 0 < J) (hc : close J z v) :
    2 ^ (k+7) ≤ 3200 * (hankel J v).rank ^ 2 := by
  let p : ℝ := 2 ^ (k+2)
  let b := (J:ℝ) / Real.sqrt p
  have hp : 0 < p := by dsimp [p]; positivity
  have hj : 0 < (J:ℝ) := by exact_mod_cast hpos
  have hb : 0 < b := div_pos hj (Real.sqrt_pos_of_pos hp)
  have ha : gramBound (hankel J (phase z)) b := by
    intro r
    refine (shell_gram_row hz hJ r).trans_eq ?_
    change (J:ℝ) * (J / p) = (J / Real.sqrt p)^2
    rw [div_pow, Real.sq_sqrt hp.le]
    ring
  have hc' (s : Fin J) : energy (fun r => hankel J v r s) ≤ 5 * J := by
    simpa only [hankel_apply, add_comm] using close_energy hz hc s
  have ht := (close_correlation hz hJ hc).trans
    (correlation_bound hb.le (gram_passes hb ha) (hankel J v) (close_energy hz hc) hc')
  have hr : Real.sqrt p ≤ 10 * ((hankel J v).rank : ℝ) := by
    unfold b at ht
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos_of_pos hp)] at ht
    apply le_of_mul_le_mul_left _ (pow_pos hj 2)
    linarith
  have hf := pow_le_pow_left₀ (Real.sqrt_nonneg p) hr 2
  rw [Real.sq_sqrt hp.le] at hf
  have he : (2:ℝ)^(k + 7) ≤ 3200 * ((hankel J v).rank:ℝ)^2 := by
    rw [show (2:ℝ)^(k+7) = 32 * p by dsimp only [p]; ring]
    linarith
  exact_mod_cast he

end
end VerticalPrediction
