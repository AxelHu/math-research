import Mathlib.Tactic.LinearCombination
import SmallCharacteristic.Cubic
import SmallCharacteristic.RootCount

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {p a s : ℕ}

/-- A nonzero Wronskian makes the constant and leading vectors independent. -/
theorem independent {A B : K[X]} {h : ℕ}
    (ha : A = C (A.coeff 0) + C (A.coeff h) * X ^ h)
    (hb : B = C (B.coeff 0) + C (B.coeff h) * X ^ h)
    (hn : wronskian A B ≠ 0) :
    A.coeff 0 * B.coeff h - B.coeff 0 * A.coeff h ≠ 0 := by
  intro he
  apply hn
  have hzero : C (A.coeff 0) * C (B.coeff h) - C (B.coeff 0) * C (A.coeff h) = 0 := by
    rw [← map_mul, ← map_mul, ← map_sub, he, map_zero]
  rw [wronskian, ha, hb]
  simp only [map_add, derivative_mul, derivative_C, zero_mul, zero_add]
  linear_combination -derivative (X ^ h) * hzero

/-- After the geometric coordinate change, the homogeneous pair of the
rational map is a nondegenerate projective transform of the power map. -/
theorem normalized_power [Infinite K] [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    {A B : K[X]} {u v w z c : K}
    (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hid : A ^ (s + 1) - B ^ (s + 1) =
      (C u + X ^ (s ^ 2) * C w) ^ s + (C v + X ^ (s ^ 2) * C z) ^ s * X)
    (hc : c ≠ 0) (hw : wronskian A B = C c * X ^ (s * (s - 1))) :
    ∃ u₀ u₁ v₀ v₁ : K, A = C u₀ + C u₁ * X ^ (s ^ 2 - s + 1) ∧
      B = C v₀ + C v₁ * X ^ (s ^ 2 - s + 1) ∧ u₀ * v₁ - v₀ * u₁ ≠ 0 := by
  obtain ⟨M, hb, he, hm, _, _⟩ := subline_matrix hs hs3 hcop hdeg hid
  have hw0 : wronskian A B ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  let d := (iterateFrobeniusEquiv K p a).symm c
  have hc' : d ^ s = c := by
    rw [hs, ← iterateFrobeniusEquiv_def]
    exact (iterateFrobeniusEquiv K p a).apply_symm_apply _
  have hd : d ≠ 0 := by
    intro h
    rw [h, zero_pow (show s ≠ 0 by omega)] at hc'
    exact hc hc'.symm
  have hdet : M.det = C d * X ^ (s - 1) := by
    have hinj : Function.Injective (fun P : K[X] => P ^ s) := by
      subst s
      exact iterateFrobenius_inj K[X] p a
    apply hinj
    dsimp only
    rw [he, hw, mul_pow, ← C_pow, hc', ← pow_mul, Nat.mul_comm (s - 1)]
  have hv (i : Fin 2) : (![A, B] i).natDegree ≤ s ^ 2 - s + 1 := by
    have hs' : 1 + s * (s - 1) = s ^ 2 - s + 1 := by
      rw [Nat.mul_sub, Nat.mul_one, sq, Nat.add_comm]
    rw [hs'] at hdeg
    fin_cases i
    · exact (le_max_left _ _).trans_eq hdeg
    · exact (le_max_right _ _).trans_eq hdeg
  have himage : M *ᵥ ![A, B] =
      (fun j => C (![u, v] j)) + (X ^ (s ^ 2) : K[X]) • (fun j => C (![w, z] j)) := by
    rw [hm]
    funext i
    fin_cases i <;> rfl
  have h := cubic_normal_form hs3 hd hdet hb hv himage
  exact ⟨_, _, _, _, h 0, h 1, independent (h 0) (h 1) hw0⟩

end SmallCharacteristic.Inverse
