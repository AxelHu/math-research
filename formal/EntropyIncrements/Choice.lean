import EntropyIncrements.FamilyEstimate
import Mathlib.Data.Real.Sqrt

/-!
# Choosing the shifts from the candidate value of the sum

Each positive block is scaled to the same target. If a block has
zero entropy we set both the shift and the new probability to zero.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H K : ℝ}

def totalPower (w L : J → ℝ) := ∑ j, w j * shifted (L j)

namespace RealData

variable (A : RealData w H L)

include A

theorem total_nonneg : 0 ≤ totalPower w L :=
  sum_nonneg fun j _ => mul_nonneg (A.weight j) (sq_nonneg _)

theorem part_size (j : J) : 0 ≤ exp (L j) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (A.part j).terminal)

theorem part_bound (hK : exp H - 1 ≤ K) (j : J) : exp (L j) - 1 ≤ K :=
  (sub_le_sub_right (exp_le_exp.mpr (A.part_le j)) _).trans hK

def choice (hp : 0 < K) (hb : exp H-1 ≤ K) (hs : totalPower w L = K^2) :
    Allocation w where
  θ j := w j * shifted (L j)/K^2
  h j := log (K/(exp (L j)-1))
  pos j := div_nonneg (mul_nonneg (A.weight j) (sq_nonneg _)) (sq_nonneg _)
  length j := by
    rcases (A.part_size j).eq_or_lt with he|he
    · rw [← he,div_zero,log_zero]
    exact log_nonneg ((one_le_div he).mpr (A.part_bound hb j))
  total := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← totalPower,hs,mul_inv_cancel₀ (by positivity)]
  cap j := by
    rcases (A.part_size j).eq_or_lt with he|he
    · simp only [shifted,← he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero,zero_div,zero_mul]
      exact A.weight j
    rw [two_mul,exp_add,exp_log (div_pos hp he),shifted]
    apply le_of_eq
    field_simp

variable (hp : 0 < K) (hb : exp H-1 ≤ K) (hs : totalPower w L = K^2)

theorem positive_mass (j : J) (hw : 0 < w j) (hl : 0 < L j) :
    0 < (A.choice hp hb hs).θ j := by
  have h : 0 < exp (L j)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  exact div_pos (mul_pos hw (pow_pos h _)) (pow_pos hp _)

theorem positive_length (j : J) (hl : 0 < L j) (hu : exp (L j)-1 < K) :
    0 < (A.choice hp hb hs).h j :=
  log_pos ((one_lt_div (sub_pos.mpr (Real.one_lt_exp_iff.mpr hl))).mpr hu)

theorem common_value (j : J) :
    (A.choice hp hb hs).payment L j = (A.choice hp hb hs).θ j * log (1+K) := by
  rcases (A.part_size j).eq_or_lt with he|he
  · have hz : (A.choice hp hb hs).θ j = 0 := by
      change w j * (exp (L j)-1)^2 / K^2 = 0
      rw [← he]
      ring
    rw [Allocation.payment,hz,zero_mul,zero_mul]
  have hi : exp ((A.choice hp hb hs).h j) = K/(exp (L j)-1) :=
    Real.exp_log (div_pos hp he)
  rw [Allocation.payment,hi,div_mul_cancel₀ _ he.ne']

theorem common_sum :
    (∑ j, (A.choice hp hb hs).payment L j) = log (1+K) := by
  simp_rw [A.common_value hp hb hs]
  rw [← sum_mul,(A.choice hp hb hs).total,one_mul]

end RealData
end EntropyIncrements
