import SmallCharacteristic.Poles

/-!
The full polynomial implication after target normalization and the
choice of an unramified source infinity. Both critical points and
the power decomposition are obtained within this one chart.
-/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {s p a : ℕ}

theorem independent_pair {A B P Q : K[X]} {u v w z : K}
    (ha : A = C u * P + C v * Q)
    (hb : B = C w * P + C z * Q)
    (hn : wronskian A B ≠ 0) : u * z - w * v ≠ 0 := by
  intro he
  apply hn
  have hzero : C u * C z - C w * C v = 0 := by
    rw [← map_mul, ← map_mul, ← map_sub, he, map_zero]
  rw [wronskian, ha, hb]
  simp only [map_add, derivative_mul, derivative_C, zero_mul, zero_add]
  linear_combination (derivative P * Q - P * derivative Q) * hzero

theorem solve_at_two_roots [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {M : Mat K} {v : Vec K} {u w : Fin 2 → K} {x y d : K}
    (hxy : x ≠ y) (hd : d ≠ 0)
    (hfac : M.det = C d * ((X - C x) ^ (s - 1) * (X - C y) ^ (s - 1)))
    (hb : Bounded M (s - 1))
    (he : M *ᵥ v = (fun j => C (u j)) + (X ^ (s * s) : K[X]) • (fun j => C (w j))) :
    ∀ i, ∃ b c : K, v i =
      C b * (X - C x) ^ (1 + s * (s - 1)) + C c * (X - C y) ^ (1 + s * (s - 1)) := by
  have h := congrArg (fun a : Vec K => M.adjugate *ᵥ a) he
  dsimp only at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    mulVec_add, mulVec_smul] at h
  intro i
  have hn : s * s = p ^ (a + a) := by rw [pow_add, hs]
  have hl : s - 1 ≤ s * s := (Nat.sub_le _ _).trans (by nlinarith)
  have hg : 1 + s * (s - 1) = s * s - (s - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : s ≤ s * s := by nlinarith
    omega
  rw [hg]
  exact two_pole_elimination hn
    (constant_vector_bound (adjugate_bound hb) u i)
    (constant_vector_bound (adjugate_bound hb) w i)
    hl hxy hd hfac (congrFun h i)

variable [Infinite K]

omit [Infinite K] in
theorem constant_root [ExpChar K p] [PerfectRing K p] (hs : s = p ^ a)
    (u w : K) : ∃ P : K[X], C u + X ^ (s * s) * C w = P ^ s := by
  let R := (iterateFrobeniusEquiv K p a).symm
  refine ⟨C (R u) + X ^ s * C (R w), ?_⟩
  have hr (z : K) : (R z) ^ s = z := by
    rw [hs, ← iterateFrobeniusEquiv_def]
    exact (iterateFrobeniusEquiv K p a).apply_symm_apply _
  have hpow (P Q : K[X]) : (P + Q) ^ s = P ^ s + Q ^ s := by
    rw [hs, add_pow_expChar_pow]
  rw [hpow, mul_pow, ← C_pow, ← C_pow, hr, hr, ← pow_mul]

/-- The cubic subline theorem in polynomial coordinates. Neither the
existence of two critical points nor their positions are assumed. -/
theorem subline_power [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B : K[X]} {u v w z : K} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) =
      (C u + X ^ (s * s) * C w) ^ s + (C v + X ^ (s * s) * C z) ^ s * X)
    (hsplit : (wronskian A B).Splits)
    (hfull : (wronskian A B).natDegree = s * (2 * (s - 1))) :
    ∃ x y b c e f : K, x ≠ y ∧ b * f - e * c ≠ 0 ∧
      A = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * (X - C y) ^ (1 + s * (s - 1)) ∧
      B = C e * (X - C x) ^ (1 + s * (s - 1)) + C f * (X - C y) ^ (1 + s * (s - 1)) := by
  classical
  obtain ⟨M, hb, he, hm, hu, _, hr⟩ := subline_matrix hs hs3 hcop hdeg hid
  have hw : wronskian A B ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hfull
    exact (Nat.mul_pos (show 0 < s by omega) (show 0 < 2 * (s - 1) by omega)).ne hfull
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
  rw [← he] at hsplit hfull
  rw [natDegree_pow] at hfull
  have hspl := hsplit.of_dvd (pow_ne_zero _ hd) (dvd_pow_self M.det (by omega : s ≠ 0))
  have hc := F.two_points hs hs3 hu hspl (Nat.mul_left_cancel (by omega) hfull)
  obtain ⟨x, y, d, hxy, hdn, hfac⟩ := two_root_factorization hd hspl hc.1 hc.2
  have himage : M *ᵥ ![A, B] =
      (fun j => C (![u, v] j)) + (X ^ (s * s) : K[X]) • (fun j => C (![w, z] j)) := by
    rw [hm]
    funext i
    fin_cases i <;> rfl
  have h := solve_at_two_roots hs hs3 hxy hdn hfac hb himage
  obtain ⟨b, c, hA⟩ := h 0
  obtain ⟨e, f, hB⟩ := h 1
  exact ⟨x, y, b, c, e, f, hxy, independent_pair hA hB hw, hA, hB⟩

end SmallCharacteristic.Inverse
