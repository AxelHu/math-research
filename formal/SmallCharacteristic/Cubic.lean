import SmallCharacteristic.Chart

/-! After placing the two determinant zeros at zero and infinity,
there is a direct gap argument for the final power map. -/

open Matrix Polynomial

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {s l : ℕ}

theorem constant_vector_bound {M : Mat K} (hb : Bounded M l)
    (u : Fin 2 → K) (i : Fin 2) :
    ((M *ᵥ (fun j => C (u j))) i).natDegree ≤ l := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by rw [natDegree_C, Nat.add_zero]; exact hb i 0)
  · exact natDegree_mul_le.trans (by rw [natDegree_C, Nat.add_zero]; exact hb i 1)

theorem eliminate_middle {P Q F : K[X]} {a : K} {m h : ℕ} (ha : a ≠ 0)
    (hp : P.natDegree ≤ m) (hq : 0 < h)
    (hf : F.natDegree ≤ h)
    (he : C a * X ^ m * F = P + X ^ (m + h) * Q) :
    F = C (F.coeff 0) + C (F.coeff h) * X ^ h := by
  apply Polynomial.ext
  intro n
  rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
  by_cases hn : n = 0
  · subst n
    simp [Ne.symm (Nat.ne_of_gt hq)]
  by_cases heq : n = h
  · subst n
    simp [hn]
  rw [if_neg hn, if_neg heq, add_zero]
  by_cases hn' : h < n
  · exact coeff_eq_zero_of_natDegree_lt (hf.trans_lt hn')
  have h := congrArg (fun R : K[X] => R.coeff (n + m)) he
  dsimp only at h
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_add,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < n + m by omega),
    coeff_X_pow_mul', if_neg (by omega), zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left ha

/-- The numerator pair is a constant vector plus X^h times a constant
vector. Only boundedness of the adjugate is needed in this last step.
The Hasse argument is used earlier, to locate the two determinant zeros. -/
theorem cubic_normal_form {M : Mat K} {v : Vec K} {a : K}
    {u w : Fin 2 → K} (hs : 3 ≤ s)
    (ha : a ≠ 0) (hd : M.det = C a * X ^ (s - 1))
    (hb : Bounded M (s - 1))
    (hdeg : ∀ i, (v i).natDegree ≤ s ^ 2 - s + 1)
    (he : M *ᵥ v = (fun j => C (u j)) + (X ^ (s ^ 2) : K[X]) • (fun j => C (w j))) :
    ∀ i, v i = C ((v i).coeff 0) +
      C ((v i).coeff (s ^ 2 - s + 1)) * X ^ (s ^ 2 - s + 1) := by
  have h := congrArg (fun y : Vec K => M.adjugate *ᵥ y) he
  dsimp only at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, hd,
    mulVec_add, mulVec_smul] at h
  intro i
  refine eliminate_middle ha (constant_vector_bound (adjugate_bound hb) u i)
    (by omega) (hdeg i) (Q := (M.adjugate *ᵥ fun j => C (w j)) i) ?_
  have hs2 : s ≤ s ^ 2 := by nlinarith
  rw [show s - 1 + (s ^ 2 - s + 1) = s ^ 2 by omega]
  exact congrFun h i

end SmallCharacteristic.Inverse
