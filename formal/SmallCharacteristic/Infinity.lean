import SmallCharacteristic.SublinePower

/-! Reading the possible zero at infinity from a leading degree in the
same affine chart. This avoids a projective transport hypothesis. -/

open Polynomial

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {s p a : ℕ}

theorem leading_degree [Infinite K] [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s (s - 1))
    (htop : ∃ i k : Fin 2, (F.M.adjugate i k).natDegree = s - 1) :
    (F.M.det.natDegree + 1) % s = 0 ∨
      (F.M.det.natDegree + 1) % s = s - 1 := by
  obtain ⟨i, k, hk⟩ := htop
  have hne : F.M.adjugate i k ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hk
    omega
  have hn := mul_ne_zero (pow_ne_zero (s - 1) F.nonzero) hne
  have hz := Sparse.support hs (by omega) (F.gap hs hs3 i k)
    (show (_ : K[X]).coeff _ ≠ 0 from
      by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  rw [natDegree_mul (pow_ne_zero _ F.nonzero) hne, natDegree_pow, hk,
    ← Nat.mul_succ] at hz
  exact Sparse.order_congruence (by omega) hz

theorem Chart.factorization [Infinite K] [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s (s - 1))
    (hrank : ∀ x : K, ∃ i k : Fin 2, eval x (F.M.adjugate i k) ≠ 0)
    (htop : ∃ i k : Fin 2, (F.M.adjugate i k).natDegree = s - 1)
    (hsplit : F.M.det.Splits) :
    (∃ u v d : K, u ≠ v ∧ d ≠ 0 ∧
      F.M.det = C d * ((X - C u) ^ (s - 1) * (X - C v) ^ (s - 1))) ∨
    (∃ u d : K, d ≠ 0 ∧ F.M.det = C d * (X - C u) ^ (s - 1)) := by
  classical
  by_cases hfull : F.M.det.natDegree = 2 * (s - 1)
  · obtain ⟨hc, hm⟩ := F.two_points hs hs3 hrank hsplit hfull
    exact Or.inl (two_root_factorization F.nonzero hsplit hc hm)
  have hbound := determinant_bound F.bounded
  have hres := leading_degree hs hs3 F htop
  have hr : 0 < F.M.det.natDegree ∧ F.M.det.natDegree ≤ s - 1 := by
    by_cases h : F.M.det.natDegree + 1 < s
    · rw [Nat.mod_eq_of_lt h] at hres
      omega
    · rw [Nat.mod_eq_sub_mod (show F.M.det.natDegree + 1 ≥ s by omega),
        Nat.mod_eq_of_lt (show F.M.det.natDegree + 1 - s < s by omega)] at hres
      omega
  obtain ⟨u, hu⟩ := hsplit.exists_eval_eq_zero (by
    rw [degree_eq_natDegree F.nonzero]
    exact_mod_cast hr.1.ne')
  have hm := multiplicity_lower hs3 ((rootMultiplicity_pos F.nonzero).mpr hu)
    (F.order_at hs hs3 u (hrank u))
  have hdv : (X - C u) ^ (s - 1) ∣ F.M.det :=
    dvd_trans (pow_dvd_pow _ hm) (pow_rootMultiplicity_dvd _ _)
  obtain ⟨d, he⟩ := small_quotient (pow_ne_zero _ (X_sub_C_ne_zero u)) hdv (by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact hr.2)
  exact Or.inr ⟨u, d, fun hz => F.nonzero (by simp [he, hz]), he⟩

end SmallCharacteristic.Inverse
