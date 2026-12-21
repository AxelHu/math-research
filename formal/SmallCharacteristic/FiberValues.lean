import SmallCharacteristic.PowerMap
import Mathlib.FieldTheory.Finite.Basic

/-!
From projective values on the norm-one target to the power map. The
condition at infinity uses the coefficients of the common degree h.
-/

open Polynomial

namespace SmallCharacteristic.Inverse

variable {K F : Type*} [Field K] [Field F] [Fintype F] {s h q : ℕ}

theorem bound_after_cancellation {P : K[X]} (hp : P.natDegree ≤ q + 1)
    (hc : P.coeff (q + 1) = 0) : P.natDegree ≤ q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = q + 1
  · exact he.symm ▸ hc
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem finite_values (ι : F →+* K) (hcard : Fintype.card F = q)
    {P : K[X]} (hp : P.natDegree ≤ q) (hv : ∀ x, eval (ι x) P = 0) :
    P = C (P.coeff q) * (X ^ q - X) := by
  have hq : 1 < q := hcard ▸ Fintype.one_lt_card
  let Q : K[X] := X ^ q - X
  have hdeg : Q.natDegree = q := by
    rw [show Q = _ from rfl, natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X_pow, natDegree_X]; exact hq), natDegree_X_pow]
  have hz : Q.coeff q = 1 := by
    rw [show Q = _ from rfl, coeff_sub, coeff_X_pow, if_pos rfl,
      coeff_eq_zero_of_natDegree_lt (show (X : K[X]).natDegree < q by
        rw [natDegree_X]; exact hq), sub_zero]
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ι.injective
  · intro x
    have hpow : ι x ^ q = ι x := by
      rw [← map_pow, ← hcard, FiniteField.pow_card]
    simp [hv, hpow]
  · change (P - C (P.coeff q) * Q).natDegree < Fintype.card F
    rw [hcard]
    have hbound : (P - C (P.coeff q) * Q).natDegree ≤ q :=
      (natDegree_sub_le _ _).trans (max_le hp
        (natDegree_mul_le.trans (by rw [natDegree_C, hdeg, zero_add])))
    have he : (P - C (P.coeff q) * Q).coeff q = 0 := by
      rw [coeff_sub, coeff_C_mul, hz, mul_one, sub_self]
    obtain _ | q := q
    · omega
    exact Nat.lt_succ_of_le (bound_after_cancellation hbound he)

theorem norm_nonzero {A B : K[X]} (hcop : IsCoprime A B)
    (hdeg : 0 < max A.natDegree B.natDegree) (hs : 3 ≤ s) :
    A ^ (s + 1) - B ^ (s + 1) ≠ 0 := by
  intro h
  have hl : max A.natDegree B.natDegree < max (A ^ s).natDegree (B ^ s).natDegree := by
    rw [natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]
    linarith only [hdeg, Nat.mul_le_mul_right (max A.natDegree B.natDegree) hs]
  have he : A * A ^ s + (-B) * B ^ s = 0 := by
    rw [neg_mul, ← sub_eq_add_neg, ← pow_succ', ← pow_succ']
    exact h
  have hz := short_relation hcop.pow ((le_max_left _ _).trans_lt hl)
    (by rw [natDegree_neg]; exact (le_max_right _ _).trans_lt hl) he
  rw [hz.1, neg_eq_zero.mp hz.2, natDegree_zero] at hdeg
  omega

theorem pullback (ι : F →+* K) (hcard : Fintype.card F = q)
    (hsize : (s + 1) * h = q + 1) (hs : 3 ≤ s) (hh : 0 < h)
    {A B : K[X]} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = h)
    (hv : ∀ x, (eval (ι x) A) ^ (s + 1) = (eval (ι x) B) ^ (s + 1))
    (hi : A.coeff h ^ (s + 1) = B.coeff h ^ (s + 1)) :
    ∃ c : K, c ≠ 0 ∧ A ^ (s + 1) - B ^ (s + 1) = C c * (X ^ q - X) := by
  have hbound : (A ^ (s + 1) - B ^ (s + 1)).natDegree ≤ q := by
    apply bound_after_cancellation
    · rw [← hsize]
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_pow, natDegree_pow, Nat.mul_max_mul_left, hdeg]
    · rw [← hsize, coeff_sub, coeff_pow_of_natDegree_le (show A.natDegree ≤ h by omega),
        coeff_pow_of_natDegree_le (show B.natDegree ≤ h by omega), hi, sub_self]
  have he := finite_values ι hcard hbound (by intro x; simp [hv])
  refine ⟨_, ?_, he⟩
  intro hz
  rw [hz, map_zero, zero_mul] at he
  exact norm_nonzero hcop (by omega) hs he

/-- Proposition 4.2 after identifying the target subline with the
(s+1)-st roots of unity. Every input is an actual polynomial or field
condition. No Wronskian, root-count, derivative or matrix hypothesis
remains. -/
theorem cubic_fiber_values [Infinite K] [IsAlgClosed K]
    {p a : ℕ} [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (ι : F →+* K) (hcard : Fintype.card F = s ^ 3)
    {A B : K[X]} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hv : ∀ x, (eval (ι x) A) ^ (s + 1) = (eval (ι x) B) ^ (s + 1))
    (hi : A.coeff (1 + s * (s - 1)) ^ (s + 1) =
      B.coeff (1 + s * (s - 1)) ^ (s + 1)) :
    ∃ x : K, ∃ L : K[X], DistinctPair x L ∧ ∃ b c e f : K,
      b * f - e * c ≠ 0 ∧
      A = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * L ^ (1 + s * (s - 1)) ∧
      B = C e * (X - C x) ^ (1 + s * (s - 1)) + C f * L ^ (1 + s * (s - 1)) := by
  have hsize : (s + 1) * (1 + s * (s - 1)) = s ^ 3 + 1 := by
    obtain _ | s := s
    · omega
    rw [Nat.succ_sub_one]
    ring
  obtain ⟨c, hc, he⟩ := pullback ι hcard hsize hs3 (by omega) hcop hdeg hv hi
  exact cubic_subline hs hs3 hc hcop hdeg he

end SmallCharacteristic.Inverse
