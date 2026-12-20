import LatticeStationarity.Extension
import Mathlib.FieldTheory.RatFunc.Degree

/-! In a rational function field the necessary gap is constant. A
common denominator for the finite list turns the whole tail into
a polynomial, of nonnegative degree. -/

noncomputable section

namespace LatticeStationarity

open Finset Polynomial RatFunc

variable {K : Type*} [Field K] {n g : ℕ} {S : Finset (RatFunc K)}
  {a : ℕ → RatFunc K} {z : RatFunc K}

theorem degree_power (i : ℕ) : ((RatFunc.X : RatFunc K) ^ i).intDegree = i := by
  rw [← RatFunc.algebraMap_X, ← map_pow, intDegree_polynomial, natDegree_X_pow]

theorem polynomial_expansion (hS : ∀ s ∈ S, IsLocalization.IsInteger K[X] s)
    (ha : Uses S a n) :
    IsLocalization.IsInteger K[X] (expansion RatFunc.X a n) := by
  induction n with
  | zero => exact ⟨0,by simp [expansion]⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    obtain ⟨q,hq⟩ := hS _ (ha i (Nat.lt_succ_self _))
    refine ⟨p + q * Polynomial.X ^ i, ?_⟩
    rw [map_add, map_mul, map_pow, hp, hq, RatFunc.algebraMap_X]
    simp [expansion, sum_range_succ]

theorem degree_prefix (D : ℕ) (ha : ∀ i < n, (a i).intDegree ≤ D) :
    (expansion RatFunc.X⁻¹ a n).intDegree ≤ D := by
  induction n with
  | zero => simp [expansion]
  | succ i ih =>
    let x := expansion RatFunc.X⁻¹ a i
    let y := a i * RatFunc.X⁻¹ ^ i
    have he : expansion RatFunc.X⁻¹ a (i+1) = x+y := sum_range_succ _ _
    have hh : x.intDegree ≤ D := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    rw [he]
    by_cases hy : y = 0
    · rwa [hy, add_zero]
    by_cases hz : x+y = 0
    · simp [hz]
    apply (intDegree_add_le hy hz).trans
    refine max_le hh ?_
    have hn : a i ≠ 0 := fun hi => hy (by simp [y,hi])
    unfold y
    rw [intDegree_mul hn (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)),
      inv_pow, intDegree_inv, degree_power]
    exact (add_le_of_nonpos_right (neg_nonpos.mpr (Int.natCast_nonneg _))).trans
      (ha i (Nat.lt_succ_self _))

theorem degree_suffix (hS : ∀ s ∈ S, IsLocalization.IsInteger K[X] s)
    (h : Cancellation S RatFunc.X n g z) (hz : z ≠ 0) :
    (g : ℤ) ≤ z.intDegree := by
  obtain ⟨m,b,hb,he⟩ := h.right
  obtain ⟨q,hq⟩ := polynomial_expansion hS hb
  have hq' : expansion RatFunc.X b m ≠ 0 := by
    intro h
    apply neg_ne_zero.mpr hz
    rw [he,h,mul_zero]
  rw [← intDegree_neg z, he, intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hq',
      degree_power, ← hq, intDegree_polynomial]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

end LatticeStationarity
