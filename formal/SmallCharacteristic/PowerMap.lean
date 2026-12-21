import SmallCharacteristic.Endpoints
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The subline rigidity statement as an identity in the affine polynomial
ring. No hypothesis about finite versus infinite critical points is needed. -/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] [Infinite K] {s p a : ℕ}

/-- In the original source coordinate, the right hand side is a nonzero
scalar multiple of the projective rational-point divisor. -/
theorem subline_wronskian [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B : K[X]} {c : K} (hc : c ≠ 0) (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) = C c * (X ^ (s ^ 3) - X)) :
    wronskian A B ≠ 0 := by
  intro hw
  have hrel : -derivative B * A + derivative A * B = 0 := by
    rw [wronskian] at hw
    rw [neg_mul, mul_comm (derivative B), add_comm, ← sub_eq_add_neg]
    exact hw
  have h1 := natDegree_derivative_le A
  have h2 := natDegree_derivative_le B
  have hz := short_relation hcop (by rw [natDegree_neg]; omega) (by omega) hrel
  have hdx : derivative (X ^ (s ^ 3) : K[X]) = 0 := by
    rw [pow_succ s 2, pow_mul, ← hasseDeriv_one', Sparse.power_zero hs _ (by omega)
      (by omega)]
  have h := congrArg derivative hid
  rw [map_sub, derivative_pow, derivative_pow, hz.2, neg_eq_zero.mp hz.1,
    derivative_C_mul, map_sub, hdx, derivative_X] at h
  simp [hc] at h

omit [Infinite K] in
theorem input_powers [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (c : K) :
    ∃ v w : K, C c * (X ^ (s ^ 3) - X) =
      (C (0 : K) + X ^ (s * s) * C w) ^ s +
      (C v + X ^ (s * s) * C (0 : K)) ^ s * X := by
  let R := (iterateFrobeniusEquiv K p a).symm
  have hr (z : K) : (R z) ^ s = z := by
    rw [hs, ← iterateFrobeniusEquiv_def]
    exact (iterateFrobeniusEquiv K p a).apply_symm_apply _
  refine ⟨R (-c), R c, ?_⟩
  rw [map_zero, zero_add, mul_zero, add_zero, mul_pow, ← C_pow, ← C_pow,
    hr, hr, map_neg, ← pow_mul, show s * s * s = s ^ 3 by ring]
  ring

theorem endpoints_of_identity [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B : K[X]} {u v w z : K} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) =
      (C u + X ^ (s * s) * C w) ^ s + (C v + X ^ (s * s) * C z) ^ s * X)
    (hsplit : (wronskian A B).Splits)
    (hw : wronskian A B ≠ 0) :
    ∃ x : K, ∃ L : K[X], DistinctPair x L ∧ ∃ b c e f : K,
      b * f - e * c ≠ 0 ∧
      A = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * L ^ (1 + s * (s - 1)) ∧
      B = C e * (X - C x) ^ (1 + s * (s - 1)) + C f * L ^ (1 + s * (s - 1)) := by
  obtain ⟨M, hb, he, hm, hu, ht, hr⟩ := subline_matrix hs hs3 hcop hdeg hid
  have hd : M.det ≠ 0 := fun hz => hw (by rw [← he, hz, zero_pow (show s ≠ 0 by omega)])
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
      · exact constant_root hs u w
      · exact constant_root hs v z
  }
  rw [← he] at hsplit
  have hspl := hsplit.of_dvd (pow_ne_zero _ hd) (dvd_pow_self M.det (by omega : s ≠ 0))
  have himage : F.M *ᵥ F.v =
      (fun j => C (![u, v] j)) + (X ^ (s * s) : K[X]) • (fun j => C (![w, z] j)) := by
    change M *ᵥ ![A, B] = _
    rw [hm]
    funext i
    fin_cases i <;> rfl
  obtain ⟨x, L, hL, h⟩ := solve_endpoints hs hs3 F hu ht hspl himage
  obtain ⟨b, c, hA⟩ := h 0
  obtain ⟨e, f, hB⟩ := h 1
  exact ⟨x, L, hL, b, c, e, f, independent_pair hA hB hw, hA, hB⟩

/-- Polynomial form of the entire implication in Proposition 4.2.
The assumptions are coprimality, the degree and the subline pullback
identity. DistinctPair allows a second factor at infinity. -/
theorem cubic_subline [IsAlgClosed K] [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B : K[X]} {c : K} (hc : c ≠ 0) (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) = C c * (X ^ (s ^ 3) - X)) :
    ∃ x : K, ∃ L : K[X], DistinctPair x L ∧ ∃ b c e f : K,
      b * f - e * c ≠ 0 ∧
      A = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * L ^ (1 + s * (s - 1)) ∧
      B = C e * (X - C x) ^ (1 + s * (s - 1)) + C f * L ^ (1 + s * (s - 1)) := by
  have hw := subline_wronskian hs hs3 hc hcop hdeg hid
  obtain ⟨v, w, he⟩ := input_powers hs c
  rw [he] at hid
  exact endpoints_of_identity hs hs3 hcop hdeg hid (IsAlgClosed.splits _) hw

end SmallCharacteristic.Inverse
