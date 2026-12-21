import SmallCharacteristic.Extraction

/-! The matrix and adjugate witnesses in a subline chart. -/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] [Infinite K] {p a s l : ℕ}

theorem residue_derivative [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (A B : K[X]) : derivative (A ^ s + B ^ s * X) = B ^ s := by
  rw [← hasseDeriv_one', map_add, Sparse.power_zero hs _ (by omega) (by omega),
    Sparse.power_factor hs _ _ (by omega), hasseDeriv_one', derivative_X,
    mul_one, zero_add]

theorem residue_injective [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B U V : K[X]} (he : A ^ s + B ^ s * X = U ^ s + V ^ s * X) :
    A = U ∧ B = V := by
  have h := congrArg derivative he
  rw [residue_derivative hs hs3, residue_derivative hs hs3] at h
  rw [h] at he
  have hj : Function.Injective (fun P : K[X] => P ^ s) := by
    subst s
    exact iterateFrobenius_inj K[X] p a
  exact ⟨hj (add_right_cancel he), hj h⟩

noncomputable def wronskian (A B : K[X]) := derivative A * B - A * derivative B

theorem subline_matrix [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B U V : K[X]} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * l)
    (hid : A ^ (s + 1) - B ^ (s + 1) = U ^ s + V ^ s * X) :
    ∃ M : Mat K, Bounded M l ∧ M.det ^ s = wronskian A B ∧
      M *ᵥ ![A, B] = ![U, V] ∧
      (∀ x : K, ∃ i k : Fin 2, eval x (M.adjugate i k) ≠ 0) ∧
      (∃ i k : Fin 2, (M.adjugate i k).natDegree = l) ∧
      ∀ i : Fin 2, ∃ u v : K[X], ![A, B] i = u ^ s + v ^ s * X := by
  have hgap (j : ℕ) := split_low hs hs3 A B U V hcop (by omega) hid (j := j)
  obtain ⟨u, v, ha, hu, hv⟩ := extract (l := l) hs hs3 A (by omega)
    (fun j hj hjs => (hgap j hj hjs).1)
  obtain ⟨w, z, hb, hw, hz⟩ := extract (l := l) hs hs3 B (by omega)
    (fun j hj hjs => (hgap j hj hjs).2)
  let M : Mat K := !![u, -w; v, -z]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> assumption
  · have hd : M.det = v * w - u * z := by
      simp [M, det_fin_two]
      ring
    rw [hd, wronskian, ha, hb, residue_derivative hs hs3, residue_derivative hs hs3]
    have heq : (v * w - u * z) ^ s = (v * w) ^ s - (u * z) ^ s := by
      rw [hs, sub_pow_expChar_pow]
    rw [heq, mul_pow, mul_pow]
    ring
  · have hpow (i j : K[X]) : (i * A - j * B) ^ s =
        i ^ s * A ^ s - j ^ s * B ^ s := by
      rw [hs, sub_pow_expChar_pow, mul_pow, mul_pow]
    have he : (u * A - w * B) ^ s + (v * A - z * B) ^ s * X =
        U ^ s + V ^ s * X := by
      rw [hpow, hpow, ← hid, pow_succ, pow_succ, ha, hb]
      ring
    obtain ⟨h0, h1⟩ := residue_injective hs hs3 he
    funext i
    fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg,
      h0, h1]
  · intro x
    by_contra! hz
    have hz0 := hz 0 0
    have hw0 := hz 0 1
    have hv0 := hz 1 0
    have hu0 := hz 1 1
    simp [M, adjugate_fin_two] at hz0 hw0 hv0 hu0
    have hunit := (hcop.map (evalRingHom x)).ne_zero_or_ne_zero
    change eval x A ≠ 0 ∨ eval x B ≠ 0 at hunit
    simp [ha, hb, hz0, hw0, hv0, hu0, zero_pow (show s ≠ 0 by omega)] at hunit
  · by_cases hvv : v.natDegree = l
    · exact ⟨1, 0, by simp [M, adjugate_fin_two, hvv]⟩
    by_cases hzz : z.natDegree = l
    · exact ⟨0, 0, by simp [M, adjugate_fin_two, hzz]⟩
    have low (P Q : K[X]) (hp : P.natDegree ≤ l) (hq : Q.natDegree < l) :
        (P ^ s + Q ^ s * X).natDegree ≤ s * l := by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · rw [natDegree_pow]
        exact Nat.mul_le_mul_left s hp
      · apply natDegree_mul_le.trans
        rw [natDegree_pow, natDegree_X]
        have hlt := Nat.mul_lt_mul_of_pos_left hq (show 0 < s by omega)
        omega
    have hdeg' := max_le (low _ _ hu (lt_of_le_of_ne hv hvv))
      (low _ _ hw (lt_of_le_of_ne hz hzz))
    rw [← ha, ← hb, hdeg] at hdeg'
    omega
  · intro i
    fin_cases i
    · exact ⟨u, v, ha⟩
    · exact ⟨w, z, hb⟩

end SmallCharacteristic.Inverse
