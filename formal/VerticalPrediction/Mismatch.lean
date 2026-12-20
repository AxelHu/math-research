import VerticalPrediction.Discrepancy

/-!
# A dyadic mismatch costs a fixed mean square error

The test is stable under perturbations and arbitrary unit twists. Only
the denominator bound on the exact dyadic phase is needed.
-/

namespace VerticalPrediction
noncomputable section

variable {z : ℂ} {K t : ℕ}

lemma dyadic_order (hz : z ^ (2^K) = 1) (ht : z ^ (2^t) ≠ 1) :
    ∃ r, t ≤ r ∧ r < K ∧ z ^ (2^r) = -1 := by
  induction K with
  | zero =>
    have h : z = 1 := by simpa using hz
    simp [h] at ht
  | succ K ih =>
    rw [pow_succ, pow_mul, sq_eq_one_iff] at hz
    rcases hz with h | h
    · obtain ⟨r,hr,hrK,he⟩ := ih h
      exact ⟨r,hr,by omega,he⟩
    · refine ⟨K,?_,by omega,h⟩
      by_contra! hh
      obtain ⟨d,hd⟩ := pow_dvd_pow 2 (show K+1 ≤ t by omega)
      apply ht
      rw [hd, pow_mul, pow_succ 2 K, pow_mul, h]
      norm_num

theorem predict_modulus {v : ℕ → ℂ} (hz : z ^ (2^K) = 1) (ht : 6 ≤ t)
    (hr : 3200 * (hankel (2^K) v).rank ^ 2 ≤ 2^t)
    (hc : close (2^K) z v) : z ^ (2^t) = 1 := by
  by_contra hh
  obtain ⟨r,htr,hrK,he⟩ := dyadic_order hz hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ r by omega)
  have hd := pow_dvd_pow 2 (show k+7 ≤ K by omega)
  have he' := denominator_bound he hd (by positivity) hc
  exact (not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1:ℕ) < 2)
    (show t < k+7 by omega))) (he'.trans hr)

lemma scalar_triangle (a b c : ℂ) :
    ‖a-c‖^2 ≤ 2 * ‖a-b‖^2 + 2 * ‖b-c‖^2 := by
  have h : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a-b‖ - ‖b-c‖)]

def discrepancy (J : ℕ) (a b : ℕ → ℂ) :=
  ∑ j ∈ Finset.range (2*J), ‖a j - b j‖ ^ 2

lemma discrepancy_triangle (J : ℕ) (a b c : ℕ → ℂ) :
    discrepancy J a c ≤ 2 * discrepancy J a b + 2 * discrepancy J b c := by
  simp only [discrepancy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => scalar_triangle (a j) (b j) (c j)

lemma close_of_discrepancy {J : ℕ} {v u : ℕ → ℂ} (hu : ∀ j, ‖u j‖ = 1)
    (hc : 68 * discrepancy J v (fun j => u j * (phase z j - 1)) ≤ J) :
    close J z v := by
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
    (by norm_num : (0:ℝ) ≤ 68)) hc
  have h := abs_norm_sub_norm_le (v j) (u j * (phase z j - 1))
  rw [norm_mul, hu, one_mul] at h
  simpa only [sq_abs, deviation] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem predict_twisted {v g u : ℕ → ℂ} (hz : z ^ (2^K) = 1) (ht : 6 ≤ t)
    (hr : 3200 * (hankel (2^K) v).rank ^ 2 ≤ 2^t) (hu : ∀ j, ‖u j‖ = 1)
    (hv : 272 * discrepancy (2^K) v g ≤ (↑(2^K : ℕ) : ℝ))
    (hg : 272 * discrepancy (2^K) g (fun j => u j * (phase z j - 1)) ≤ (↑(2^K : ℕ) : ℝ)) :
    z ^ (2^t) = 1 := by
  refine predict_modulus hz ht hr (close_of_discrepancy hu ?_)
  linarith [discrepancy_triangle (2^K) v g (fun j => u j * (phase z j - 1))]

end
end VerticalPrediction
