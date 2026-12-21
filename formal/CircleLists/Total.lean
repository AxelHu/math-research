import CircleLists.Test

/-! Mean energy is enough. The coefficient of each singular value can
be carried on the output side alone. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists
variable {I X Z : Type*} [Fintype I]

theorem density_total [Fintype X] [Nonempty I] (f : I → X → ℂ) (w : X → ℝ)
    (hw : ∑ x, w x ≤ 1)
    (hu : ∑ i, ∑ x, w x * ‖f i x‖ ^ 2 ≤ (Fintype.card I : ℝ)) :
    ∑ x, w x * density f x ≤ 2 := by
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp_rw [density, mul_add, mul_one, ← mul_div_assoc, mul_sum]
  rw [sum_add_distrib, ← sum_div, sum_comm (s := univ) (t := univ)
    (f := fun x i => w x * ‖f i x‖ ^ 2)]
  have h := (div_le_one hi).mpr hu
  linarith only [hw, h]

variable [Fintype Z]

theorem lower_total {K : Z → I → I → ℝ} {v : Z → ℂ} {d w : Z → ℝ}
    (f : I → Z → ℂ) (hw : ∀ z, 0 ≤ w z) (hd : ∀ z, 0 < d z)
    (hm : ∑ z, w z * d z ≤ 4)
    (hv : ∀ z, ‖v z‖ ≤ 1) (hmatch : agrees K v)
    (hpos : ∀ z u, 0 ≤ form (K z) u)
    {a : ℝ} (ha : 0 ≤ a) (h : a ≤ ∑ i, ∑ z, w z * (f i z * v z).re) :
    a ^ 2 ≤
        4 * ∑ i, ∑ j, ∑ z, w z / d z *
          (K z i j * (f i z * conj (f j z)).re) := by
  let b (z : Z) := w z / d z * form (K z) (fun i => f i z)
  have hb (z : Z) : 0 ≤ b z :=
    mul_nonneg (div_nonneg (hw _) (hd _).le) (hpos _ _)
  have hsum : a ≤
      Real.sqrt (∑ z, w z * d z) * Real.sqrt (∑ z, b z) := by
    calc
      _ ≤ ∑ i, ∑ z, w z * (f i z * v z).re := h
      _ = ∑ z, w z * ((∑ i, f i z) * v z).re := by
        rw [sum_comm]
        simp only [sum_mul, Complex.re_sum, mul_sum]
      _ ≤ ∑ z, Real.sqrt (w z * d z) * Real.sqrt (b z) := by
        exact sum_le_sum fun z _ => point_pairing _ (hv z) (hmatch z)
          (hw z) (hd z)
      _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun z => mul_nonneg (hw z) (hd z).le) hb
  have hs := pow_le_pow_left₀ ha hsum 2
  rw [mul_pow (Real.sqrt _) (Real.sqrt _), Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (hw z) (hd z).le),
    Real.sq_sqrt (sum_nonneg fun z _ => hb z)] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_right hm (sum_nonneg fun z _ => hb z)).trans ?_)
  simp only [b, form, mul_sum]
  rw [sum_comm (s := univ (α := Z))]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
end CircleLists
