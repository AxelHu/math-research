import CircleLists.Gram

/-! Compare the common pairing to the weighted Gram form. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists
variable {I Z : Type*} [Fintype I]

omit [Fintype I] in
/-- The kernel sees the entire common direction on the active set. -/
def agrees (K : Z → I → I → ℝ) (v : Z → ℂ) : Prop :=
  ∀ z, v z ≠ 0 → K z = fun _ _ => 1

theorem point_pairing {K : I → I → ℝ} (u : I → ℂ) {v : ℂ}
    (hv : ‖v‖ ≤ 1) (ha : v ≠ 0 → K = fun _ _ => 1)
    {w d : ℝ} (hw : 0 ≤ w) (hd : 0 < d) :
    w * ((∑ i, u i) * v).re ≤
        Real.sqrt (w * d) * Real.sqrt (w / d * form K u) := by
  by_cases h : v = 0
  · simp only [h, mul_zero, Complex.zero_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq : form K u = ‖∑ i, u i‖ ^ 2 := by rw [ha h, unit_form]
  have hmul : w * d * (w / d * form K u) = (w * ‖∑ i, u i‖) ^ 2 := by
    rw [hq]
    field_simp
  rw [← Real.sqrt_mul (mul_nonneg hw hd.le), hmul, Real.sqrt_sq (mul_nonneg hw (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) hw
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

variable [Fintype Z]

/-- Direct use of the real part of each phase-adjusted pairing. -/
theorem lower {K : Z → I → I → ℝ} {v : Z → ℂ} {d w : Z → ℝ}
    (f : I → Z → ℂ) (hw : ∀ z, 0 ≤ w z) (hd : ∀ z, 0 < d z)
    (hm : ∑ z, w z * d z ≤ 4)
    (hv : ∀ z, ‖v z‖ ≤ 1) (hmatch : agrees K v)
    (hpos : ∀ z u, 0 ≤ form (K z) u)
    {a : ℝ} (ha : 0 < a) (h : ∀ i, a ≤ ∑ z, w z * (f i z * v z).re) :
    ((Fintype.card I : ℝ) * a) ^ 2 ≤
        4 * ∑ i, ∑ j, ∑ z, w z / d z *
          (K z i j * (f i z * conj (f j z)).re) := by
  let b (z : Z) := w z / d z * form (K z) (fun i => f i z)
  have hb (z : Z) : 0 ≤ b z :=
    mul_nonneg (div_nonneg (hw _) (hd _).le) (hpos _ _)
  have hsum : (Fintype.card I : ℝ) * a ≤
      Real.sqrt (∑ z, w z * d z) * Real.sqrt (∑ z, b z) := by
    calc
      _ = ∑ _ : I, a := by simp
      _ ≤ ∑ i, ∑ z, w z * (f i z * v z).re := sum_le_sum fun i _ => h i
      _ = ∑ z, w z * ((∑ i, f i z) * v z).re := by
        rw [sum_comm]
        simp only [sum_mul, Complex.re_sum, mul_sum]
      _ ≤ ∑ z, Real.sqrt (w z * d z) * Real.sqrt (b z) := by
        exact sum_le_sum fun z _ => point_pairing _ (hv z) (hmatch z)
          (hw z) (hd z)
      _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun z => mul_nonneg (hw z) (hd z).le) hb
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ha.le) hsum 2
  rw [mul_pow (Real.sqrt _) (Real.sqrt _), Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (hw z) (hd z).le),
    Real.sq_sqrt (sum_nonneg fun z _ => hb z)] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_right hm (sum_nonneg fun z _ => hb z)).trans ?_)
  simp only [b, form, mul_sum]
  rw [sum_comm (s := univ (α := Z))]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
end CircleLists
