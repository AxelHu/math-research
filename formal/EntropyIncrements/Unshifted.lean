import EntropyIncrements.ExactPower

/-!
# Returning to ordinary entropy powers

The elementary identity keeps the squared mismatch term which
can also be used when one wants stability information.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ}

theorem square_identity {S : ℝ} (hs : 1 < S) (z : ℝ) :
    z^2 + (S-z)^2/(S-1) = S + S/(S-1)*(z-1)^2 := by
  have hp := sub_pos.mpr hs
  field_simp
  ring

theorem unshifted_gap (hh : 0 < H)
    (he : (∑ j, w j * shifted (L j)) ≤ shifted H) :
    (∑ j, w j * ((exp (L j))^2 + (exp H-exp (L j))^2/(exp H-1))) ≤
      (exp H)^2 + ((∑ j, w j)-1)*exp H := by
  have hp := Real.one_lt_exp_iff.mpr hh
  have hi := sub_pos.mpr hp
  calc
    _ = (∑ j, w j)*exp H + exp H/(exp H-1)*(∑ j, w j * shifted (L j)) := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [square_identity hp,shifted]
      ring
    _ ≤ (∑ j, w j)*exp H + exp H/(exp H-1)*shifted H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by
      unfold shifted
      field_simp
      ring

theorem unshifted_of_power (hh : 0 ≤ H) (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ j, L j ≤ H)
    (he : (∑ j, w j * shifted (L j)) ≤ shifted H) :
    (∑ j, w j * exp (2*L j - 2*H)) ≤ 1 + ((∑ j, w j)-1)*exp (-H) := by
  have h₀ : (∑ j, w j*(exp (L j))^2) ≤
      (exp H)^2 + ((∑ j, w j)-1)*exp H := by
    rcases hh.eq_or_lt with hz|hp
    · rw [← hz,exp_zero,one_pow,mul_one,add_sub_cancel]
      exact sum_le_sum fun j _ => mul_le_of_le_one_right (hw j)
        (pow_le_one₀ (exp_pos _).le (Real.exp_le_one_iff.mpr ((hl j).trans_eq hz.symm)))
    refine le_trans ?_ (unshifted_gap hp he)
    have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (hw j)
  calc
    _ = (∑ j, w j*(exp (L j))^2) * (exp (-H))^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg,exp_add,show -(2*H) = 2*(-H) by ring,two_mul,two_mul,
        exp_add,exp_add]
      ring
    _ ≤ ((exp H)^2 + ((∑ j, w j)-1)*exp H) * (exp (-H))^2 :=
      mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)
    _ = _ := by
      rw [exp_neg]
      field_simp

namespace RealData

variable (A : RealData w H L)

include A in
theorem unshifted : (∑ j, w j * exp (2*L j - 2*H)) ≤
    1 + ((∑ j, w j)-1)*exp (-H) :=
  unshifted_of_power A.full.terminal A.weight A.part_le A.exact_power

end RealData
end EntropyIncrements
