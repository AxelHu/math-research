import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Ring

/-! Scalar extension of #246, DirectFraction. -/

noncomputable section

open Set Polynomial

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [Field 𝕜]

variable {K : Set 𝕜} {g : 𝕜 → 𝕜} {P Q W : 𝕜[X]} {n : ℕ}

/-- A reduced rational power bounded in numerator and denominator degree
has a reduced root with both degrees divided by the exponent. -/
theorem coprime_degree_bound {A B : 𝕜[X]} (hn : 0 < n) (hc : IsCoprime A B)
    (hp : P ≠ 0) (hq : Q ≠ 0) (h : P * A ^ n = Q * B ^ n)
    (dp : P.natDegree ≤ n) (dq : Q.natDegree ≤ n) :
    A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 := by
  have ha : A ^ n ∣ Q := hc.pow.dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_left _ _)
  have hb : B ^ n ∣ P := hc.symm.pow.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_left _ _)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_one, ← natDegree_pow]
    exact (natDegree_le_of_dvd ha hq).trans dq
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_one, ← natDegree_pow]
    exact (natDegree_le_of_dvd hb hp).trans dp

/-- Cancel a possibly singular polynomial presentation of g. At common
zeros use the power identity instead of dividing by the common divisor. -/
theorem polynomial_fraction_of_power [CharZero 𝕜] (hK : K.Infinite) (hn : 0 < n)
    (dp : P.natDegree ≤ n) (dq : Q.natDegree ≤ n)
    (hp : ∀ x ∈ K, P.eval x ≠ 0) (hq : Q ≠ 0)
    (hpow : ∀ x ∈ K, Q.eval x = P.eval x * g x ^ n)
    (hw : ∀ x ∈ K, W.eval x * g x = (n : 𝕜) * Q.eval x) :
    ∃ a b c d : 𝕜, ∀ x ∈ K, c * x + d ≠ 0 ∧ g x = (a * x + b) / (c * x + d) := by
  let M := C (n : 𝕜) * Q
  have hm (x : 𝕜) (hx : x ∈ K) : M.eval x = W.eval x * g x := by
    simp [M, hw x hx]
  have hw0 : W ≠ 0 := by
    intro he
    apply hq
    apply eq_of_infinite_eval_eq
    apply hK.mono
    intro x hx
    have hh := hw x hx
    rw [he, eval_zero, zero_mul] at hh
    change Q.eval x = eval x 0
    rw [eval_zero]
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  have hp0 : P ≠ 0 := by
    obtain ⟨x, hx⟩ := hK.nonempty
    exact fun he => hp x hx (he ▸ eval_zero)
  have hid : P * M ^ n = Q * W ^ n := by
    apply eq_of_infinite_eval_eq
    apply hK.mono
    intro x hx
    change eval x (P * M ^ n) = eval x (Q * W ^ n)
    simp only [eval_mul, eval_pow, hm x hx, hpow x hx, mul_pow]
    ring
  classical
  letI := EuclideanDomain.gcdMonoid 𝕜[X]
  let G := gcd M W
  let A := M / G
  let B := W / G
  have hg : G ≠ 0 := by
    intro he
    have hd : G ∣ W := gcd_dvd_right _ _
    exact hw0 (zero_dvd_iff.mp (he ▸ hd))
  have hA : G * A = M := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hB : G * B = W := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hc : IsCoprime A B := isCoprime_div_gcd_div_gcd hw0
  have hr : P * A ^ n = Q * B ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero n hg)
    rw [← hA, ← hB, mul_pow, mul_pow] at hid
    rw [mul_left_comm, hid, mul_left_comm]
  obtain ⟨da, db⟩ := coprime_degree_bound hn hc hp0 hq hr dp dq
  obtain ⟨a, b, ha⟩ := exists_eq_X_add_C_of_natDegree_le_one da
  obtain ⟨c, d, hb⟩ := exists_eq_X_add_C_of_natDegree_le_one db
  refine ⟨a, b, c, d, ?_⟩
  intro x hx
  have hbx : B.eval x ≠ 0 := by
    have hd : B ^ n ∣ P := hc.symm.pow.dvd_of_dvd_mul_right
      (by rw [hr]; exact dvd_mul_left _ _)
    obtain ⟨r, hr'⟩ := hd
    intro he
    apply hp x hx
    rw [hr', eval_mul, eval_pow, he, zero_pow hn.ne', zero_mul]
  have hax : g x * B.eval x = A.eval x := by
    by_cases he : G.eval x = 0
    · have hz : Q.eval x = 0 := by
        have hv := (hw x hx).symm
        rw [← hB, eval_mul, he, zero_mul, zero_mul] at hv
        exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
      have hgx := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((hpow x hx).symm.trans hz)).resolve_left (hp x hx))
      have hq' := congrArg (eval x) hr
      rw [eval_mul, eval_pow, eval_mul, hz, zero_mul] at hq'
      rw [hgx, zero_mul, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq').resolve_left (hp x hx))]
    · apply mul_left_cancel₀ he
      have hv := hm x hx
      rw [← hA, ← hB, eval_mul, eval_mul] at hv
      rw [hv]
      ring
  have he := (eq_div_iff hbx).mpr hax
  simpa [ha, hb] using And.intro hbx he

end CutOverlaps.History.Direct
