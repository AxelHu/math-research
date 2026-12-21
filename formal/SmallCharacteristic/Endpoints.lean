import SmallCharacteristic.Infinity

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {s p a m h : ℕ}

theorem one_pole_elimination [ExpChar K p] (hn : m + h = p ^ a)
    {U V D F : K[X]} {x d : K}
    (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m)
    (hh : 0 < h) (hf : F.natDegree ≤ h) (hd : d ≠ 0)
    (hfac : D = C d * (X - C x) ^ m)
    (he : D * F = U + X ^ (m + h) * V) :
    ∃ b c : K, F = C b * (X - C x) ^ h + C c := by
  have hp : (taylor x U + C (x ^ (m + h)) * taylor x V).natDegree ≤ m := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_taylor]
    exact max_le hu (natDegree_mul_le.trans (by
      rw [natDegree_C, natDegree_taylor, zero_add]
      exact hv))
  have hpow : (X + C x) ^ (m + h) = X ^ (m + h) + C (x ^ (m + h)) := by
    rw [hn, add_pow_expChar_pow, C_pow]
  have heq := congrArg (taylor x) he
  rw [hfac, taylor_mul, taylor_mul, taylor_C, taylor_pow, map_sub,
    taylor_X, taylor_C, add_sub_cancel_right, map_add, taylor_mul, taylor_X_pow,
    hpow, add_mul, ← add_assoc, add_right_comm] at heq
  have hs := eliminate_middle hd hp hh (by rw [natDegree_taylor]; exact hf)
    (F := taylor x F) (Q := taylor x V) heq
  refine ⟨(taylor x F).coeff h, (taylor x F).coeff 0, ?_⟩
  apply taylor_injective x
  rw [map_add, taylor_C, taylor_mul, taylor_C, taylor_pow, map_sub,
    taylor_X, taylor_C, add_sub_cancel_right, add_comm]
  exact hs

theorem solve_at_one_root [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {M : Mat K} {v : Vec K} {u w : Fin 2 → K} {x d : K}
    (hd : d ≠ 0) (hfac : M.det = C d * (X - C x) ^ (s - 1))
    (hb : Bounded M (s - 1)) (hv : ∀ i, (v i).natDegree ≤ 1 + s * (s - 1))
    (he : M *ᵥ v = (fun j => C (u j)) + (X ^ (s * s) : K[X]) • (fun j => C (w j))) :
    ∀ i, ∃ b c : K, v i = C b * (X - C x) ^ (1 + s * (s - 1)) + C c := by
  have h := congrArg (fun a : Vec K => M.adjugate *ᵥ a) he
  dsimp only at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul] at h
  intro i
  have hn : s - 1 + (1 + s * (s - 1)) = s * s := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : s ≤ s * s := by nlinarith
    omega
  have hn' : s - 1 + (1 + s * (s - 1)) = p ^ (a + a) := by rw [hn, pow_add, hs]
  apply one_pole_elimination hn'
    (constant_vector_bound (adjugate_bound hb) u i)
    (constant_vector_bound (adjugate_bound hb) w i)
    (by omega) (hv i) hd hfac
  rw [hn]
  exact congrFun h i

/-- The second form can be either the indicated affine factor or the
homogeneous factor represented by 1 in this chart. -/
def DistinctPair (x : K) (L : K[X]) : Prop :=
  L = 1 ∨ ∃ y : K, x ≠ y ∧ L = X - C y

theorem solve_endpoints [Infinite K] [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s (s - 1))
    (hrank : ∀ x : K, ∃ i k : Fin 2, eval x (F.M.adjugate i k) ≠ 0)
    (htop : ∃ i k : Fin 2, (F.M.adjugate i k).natDegree = s - 1)
    (hsplit : F.M.det.Splits)
    {u w : Fin 2 → K}
    (he : F.M *ᵥ F.v = (fun j => C (u j)) + (X ^ (s * s) : K[X]) • (fun j => C (w j))) :
    ∃ x : K, ∃ L : K[X], DistinctPair x L ∧ ∀ i, ∃ b c : K,
      F.v i = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * L ^ (1 + s * (s - 1)) := by
  rcases F.factorization hs hs3 hrank htop hsplit with
    ⟨x, y, d, hxy, hd, hfac⟩ | ⟨x, d, hd, hfac⟩
  · exact ⟨x, X - C y, Or.inr ⟨y, hxy, rfl⟩,
      solve_at_two_roots hs hs3 hxy hd hfac F.bounded he⟩
  · have hv (i : Fin 2) : (F.v i).natDegree ≤ 1 + s * (s - 1) := by
      rw [← F.degree]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    refine ⟨x, 1, Or.inl rfl, ?_⟩
    simpa only [one_pow, mul_one] using solve_at_one_root hs hs3 hd hfac F.bounded hv he

end SmallCharacteristic.Inverse
