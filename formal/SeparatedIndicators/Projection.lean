import ThreeIndicators.HigherHolder

/-!
The algebraic certificate behind the weighted decreasing regression.
The edges may be any finite directed family. A path gives the application.
-/

noncomputable section
namespace SeparatedIndicators
open Finset

variable {ι ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype ε]
variable {B V : ι → ℝ} {s t : ε → ι} {τ α : ε → ℝ} {p q : ℝ}

def balanced (B V : ι → ℝ) (s t : ε → ι) (τ α : ε → ℝ) :=
  ∀ i, B i = V i + ∑ e,
    ((if t e = i then α e else 0) - (if s e = i then τ e * α e else 0))

theorem balance_sum (hb : balanced B V s t τ α) (x : ι → ℝ) :
    ∑ i, B i*x i = ∑ i, V i*x i + ∑ e, α e*(x (t e)-τ e*x (s e)) := by
  simp only [hb _,add_mul,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  ring

theorem balance_upper (hb : balanced B V s t τ α) (ha : ∀ e, 0 ≤ α e)
    {x : ι → ℝ} (hc : ∀ e, x (t e) ≤ τ e*x (s e)) :
    ∑ i, B i*x i ≤ ∑ i, V i*x i := by
  rw [balance_sum hb x]
  exact add_le_of_nonpos_right (sum_nonpos fun e _ =>
    mul_nonpos_of_nonneg_of_nonpos (ha e) (sub_nonpos.mpr (hc e)))

theorem balance_tight (hb : balanced B V s t τ α) {y : ι → ℝ}
    (he : ∀ e, α e = 0 ∨ y (t e) = τ e*y (s e)) :
    ∑ i, B i*y i = ∑ i, V i*y i := by
  rw [balance_sum hb y]
  apply add_eq_left.mpr
  exact sum_eq_zero fun e _ => mul_eq_zero.mpr ((he e).imp_right sub_eq_zero.mpr)

theorem projected_upper (hpq : p.HolderConjugate q) (hv : ∀ i, 0 ≤ V i)
    (hb : balanced B V s t τ α) (ha : ∀ e, 0 ≤ α e) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ e, x (t e) ≤ τ e*x (s e)) :
    ∑ i, B i*x i ≤ (∑ i, (V i)^p)^p⁻¹ * (∑ i, (x i)^q)^q⁻¹ := by
  have hl := Real.inner_le_Lp_mul_Lq univ V x hpq
  simp only [one_div,abs_of_nonneg (hv _),abs_of_nonneg (hx _)] at hl
  exact (balance_upper hb ha hc).trans hl

theorem projected_value (hpq : p.HolderConjugate q) (hv : ∀ i, 0 < V i)
    (hb : balanced B V s t τ α) {y : ι → ℝ} (hy : ∀ i, y i = (V i)^(p-1))
    (he : ∀ e, α e = 0 ∨ y (t e) = τ e*y (s e)) :
    ∑ i, B i*y i = ∑ i, (V i)^p ∧ ∑ i, (y i)^q = ∑ i, (V i)^p := by
  rw [balance_tight hb he]
  constructor
  · apply sum_congr rfl
    intro i _
    rw [hy,Real.rpow_sub_one (hv i).ne',mul_div_cancel₀ _ (hv i).ne']
  · apply sum_congr rfl
    intro i _
    have h : (p-1)*q = p := by
      rw [← hpq.div_conj_eq_sub_one,div_mul_cancel₀ _ hpq.symm.ne_zero]
    rw [hy,← Real.rpow_mul (hv i).le,h]

end SeparatedIndicators
