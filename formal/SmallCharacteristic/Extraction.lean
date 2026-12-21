import SmallCharacteristic.Chart
import Mathlib.FieldTheory.Perfect

/-! Extracting matrix entries directly from the subline identity. -/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] [Infinite K] {p a s l : ℕ}

theorem split_low [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (A B U V : K[X]) (hcop : IsCoprime A B)
    (hpos : 0 < max A.natDegree B.natDegree)
    (hid : A ^ (s + 1) - B ^ (s + 1) = U ^ s + V ^ s * X)
    {j : ℕ} (hj : 2 ≤ j) (hjs : j < s) :
    hasseDeriv j A = 0 ∧ hasseDeriv j B = 0 := by
  have he := congrArg (hasseDeriv j (R := K)) hid
  rw [pow_succ, pow_succ, map_sub, map_add, Sparse.power_factor hs _ _ hjs,
    Sparse.power_factor hs _ _ hjs, Sparse.power_zero hs _ (by omega) hjs,
    Sparse.power_factor hs _ _ hjs, hasseDeriv_X _ hj, mul_zero, zero_add] at he
  have hl : max A.natDegree B.natDegree < max (A ^ s).natDegree (B ^ s).natDegree := by
    rw [natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]
    linarith only [hpos, Nat.mul_le_mul_right (max A.natDegree B.natDegree) hs3]
  have huv : hasseDeriv j A * A ^ s + (-(hasseDeriv j B)) * B ^ s = 0 := by
    rw [neg_mul, ← sub_eq_add_neg, mul_comm, mul_comm (hasseDeriv j B)]
    exact he
  have hz := short_relation hcop.pow
    ((natDegree_hasseDeriv_le A j).trans_lt <|
      ((Nat.sub_le _ _).trans (le_max_left _ _)).trans_lt hl)
    (by rw [natDegree_neg]
        exact (natDegree_hasseDeriv_le B j).trans_lt <|
          ((Nat.sub_le _ _).trans (le_max_right _ _)).trans_lt hl) huv
  exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

theorem extract [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s) (F : K[X])
    (hb : F.natDegree ≤ 1 + s * l)
    (hz : ∀ j, 2 ≤ j → j < s → hasseDeriv j F = 0) :
    ∃ A B : K[X], F = A ^ s + B ^ s * X ∧ A.natDegree ≤ l ∧ B.natDegree ≤ l := by
  let R := iterateFrobeniusEquiv K p a
  let term (i : ℕ) := C (R.symm (F.coeff i)) * X ^ (i / s)
  let piece (r i : ℕ) := if i % s = r then term i else 0
  have hdegree (r : ℕ) : (∑ i ∈ F.support, piece r i).natDegree ≤ l := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    dsimp only [piece]
    split
    · apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add, natDegree_X_pow]
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rw [Nat.succ_mul, Nat.mul_comm l]
      have := le_natDegree_of_mem_supp i hi
      omega
    · simp
  refine ⟨_, _, ?_, hdegree 0, hdegree 1⟩
  have power (j : ℕ) : (∑ i ∈ F.support, piece j i) ^ s =
      ∑ i ∈ F.support, piece j i ^ s := by
    simp only [hs, ← iterateFrobenius_def, map_sum]
  rw [power, power, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine F.as_sum_support_C_mul_X_pow.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have hv := Sparse.support hs (by omega) hz (mem_support_iff.mp hi)
  have he : term i ^ s = C (F.coeff i) * X ^ (s * (i / s)) := by
    have hroot : (R.symm (F.coeff i)) ^ s = F.coeff i := by
      rw [hs, ← iterateFrobeniusEquiv_def]
      exact R.apply_symm_apply _
    rw [show term i = _ from rfl, mul_pow, ← C_pow, hroot, ← pow_mul, Nat.mul_comm]
  have hpos : s ≠ 0 := by omega
  have hmod := Nat.mod_add_div i s
  rcases (show i % s = 0 ∨ i % s = 1 by omega) with h | h
  · simp only [piece, h, if_true, if_neg zero_ne_one, he, zero_pow hpos, zero_mul,
      add_zero]
    rw [show s * (i / s) = i by omega]
  · simp only [piece, h, if_neg one_ne_zero, if_true, he, zero_pow hpos, zero_add]
    rw [mul_assoc, ← pow_succ, show s * (i / s) + 1 = i by omega]

end SmallCharacteristic.Inverse
