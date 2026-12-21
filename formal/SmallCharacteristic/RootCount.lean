import SmallCharacteristic.Subline
import Mathlib.Algebra.Polynomial.Splits

/-! From the subline equation to the two-point Wronskian divisor
in a chart whose point at infinity is not a ramification point. -/

open Polynomial

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] [Infinite K] {p a s l : ℕ}

theorem translate_hasse (F : K[X]) (x : K) (j : ℕ) :
    hasseDeriv j (taylor x F) = taylor x (hasseDeriv j F) := by
  apply Polynomial.funext
  intro y
  rw [← taylor_coeff, taylor_taylor, taylor_coeff, taylor_eval]

theorem Chart.order_at [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s l) (x : K)
    (hrank : ∃ i k : Fin 2, eval x (F.M.adjugate i k) ≠ 0) :
    rootMultiplicity x F.M.det % s = 0 ∨ rootMultiplicity x F.M.det % s = s - 1 := by
  obtain ⟨i, k, hr⟩ := hrank
  obtain ⟨E, he, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ F.nonzero x
  have hdet : taylor x F.M.det = X ^ rootMultiplicity x F.M.det * taylor x E := by
    conv_lhs => rw [he]
    rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  have hne : (taylor x E).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero]
    exact fun h => hd (dvd_iff_isRoot.mpr h)
  have hunit : (taylor x (F.M.adjugate i k)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero]
    exact hr
  apply Sparse.local_multiplicity hs (by omega) hdet hne hunit
  intro j hj hjs
  rw [← taylor_pow, ← taylor_mul, translate_hasse, F.gap hs hs3 i k j hj hjs, map_zero]

omit [Infinite K] in
theorem power_order (P : K[X]) (hne : P ≠ 0) (x : K) (n : ℕ) :
    rootMultiplicity x (P ^ n) = n * rootMultiplicity x P := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hne) hne),
      ih, Nat.succ_mul]

/-- The first input is the determinant identity of the chart.
The second one says the residual projective point at infinity is
unramified, so the affine degree counts the entire divisor. -/
theorem Chart.two_points [DecidableEq K] [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s (s - 1))
    (hrank : ∀ x : K, ∃ i k : Fin 2, eval x (F.M.adjugate i k) ≠ 0)
    (hsplit : F.M.det.Splits)
    (hdeg : F.M.det.natDegree = 2 * (s - 1)) :
    F.M.det.roots.toFinset.card = 2 ∧
    ∀ x ∈ F.M.det.roots.toFinset, rootMultiplicity x F.M.det = s - 1 := by
  let S := F.M.det.roots.toFinset
  let m : S → ℕ := fun i => rootMultiplicity i.val F.M.det
  have hm (i : S) : 0 < m i :=
    (rootMultiplicity_pos F.nonzero).mpr
      ((mem_roots F.nonzero).mp (Multiset.mem_toFinset.mp i.property))
  have hsum : ∑ i, m i = 2 * (s - 1) := by
    have h := F.M.det.roots.toFinset_sum_count_eq
    simp only [count_roots] at h
    rw [← hdeg, hsplit.natDegree_eq_card_roots, ← h]
    exact Finset.sum_attach S (fun i => rootMultiplicity i F.M.det)
  obtain ⟨hc, he⟩ := cubic_divisor m hs3 hm
    (fun i => F.order_at hs hs3 i.val (hrank i.val)) hsum
  rw [Fintype.card_coe] at hc
  exact ⟨hc, fun x hx => he ⟨x, hx⟩⟩

/-- For the actual subline equation in a generic source chart, the affine
Wronskian has exactly two distinct roots, each of order s(s-1). -/
theorem subline_critical_points [DecidableEq K] [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B U V : K[X]} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) = U ^ (s * s) + V ^ (s * s) * X)
    (hsplit : (wronskian A B).Splits)
    (hfull : (wronskian A B).natDegree = s * (2 * (s - 1))) :
    (wronskian A B).roots.toFinset.card = 2 ∧
      ∀ x ∈ (wronskian A B).roots.toFinset,
        rootMultiplicity x (wronskian A B) = s * (s - 1) := by
  rw [pow_mul, pow_mul] at hid
  obtain ⟨M, hb, he, hm, hu, _, hr⟩ := subline_matrix hs hs3 hcop hdeg hid
  have hd : M.det ≠ 0 := by
    intro hz
    rw [← he, hz, zero_pow (show s ≠ 0 by omega), natDegree_zero] at hfull
    exact (Nat.mul_pos (show 0 < s by omega) (show 0 < 2 * (s - 1) by omega)).ne hfull
  let F : Chart K s (s - 1) := {
    M := M
    v := ![A, B]
    nonzero := hd
    coprime := hcop
    degree := hdeg
    bounded := hb
    residues := hr
    image := by
      rw [hm]
      intro i
      fin_cases i
      · exact ⟨U, rfl⟩
      · exact ⟨V, rfl⟩
  }
  rw [← he] at hsplit hfull ⊢
  rw [natDegree_pow] at hfull
  have hc := F.two_points hs hs3 hu
    (hsplit.of_dvd (pow_ne_zero _ hd) (dvd_pow_self M.det (by omega)))
    (Nat.mul_left_cancel (by omega) hfull)
  rw [roots_pow, Multiset.toFinset_nsmul _ _ (by omega)]
  refine ⟨hc.1, fun x hx => ?_⟩
  rw [power_order _ hd]
  exact congrArg (s * ·) (hc.2 x hx)

end SmallCharacteristic.Inverse
