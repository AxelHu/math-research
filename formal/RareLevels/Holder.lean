import RareLevels.Powers

/-! Two applications of Hölder. The first is in each region and the
second combines the main coordinate with the whole rare contribution. -/

noncomputable section
namespace RareLevels
open Finset

variable {p q A : ℝ} {J K : Type*} [Fintype J] [Fintype K]

def norm (p : ℝ) (y : J → ℝ) := (∑ j, y j ^ p) ^ (1/p)

theorem norm_nonneg (p : ℝ) {y : J → ℝ} (hy : ∀ j, 0 ≤ y j) :
    0 ≤ norm p y := Real.rpow_nonneg
      (sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _) _

theorem dots_bound (hpq : p.HolderConjugate q)
    {b y : K → J → ℝ} (hb : ∀ c j, 0 ≤ b c j) (hy : ∀ c j, 0 ≤ y c j)
    (hB : ∀ c, ∑ j, b c j ^ q ≤ 1-A^q) :
    ∑ c, ∑ j, b c j * y c j ≤ (1-A^q)^(1/q) * ∑ c, norm p (y c) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun c _ => ?_
  apply le_trans (Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq.symm
    (fun j _ => hb c j) (fun j _ => hy c j))
  have h₀ : 0 ≤ ∑ j, b c j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (hb c j) _
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h₀ (hB c)
    (one_div_nonneg.mpr hpq.symm.pos.le)) (norm_nonneg p (hy c))

theorem two_term (hpq : p.HolderConjugate q) (ha : 0 ≤ A) (hA : A^q ≤ 1)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hle : z ≤ A*x + (1-A^q)^(1/q)*y) :
    z^p ≤ x^p + y^p := by
  let b : Bool → ℝ := fun i => if i then A else (1-A^q)^(1/q)
  let t : Bool → ℝ := fun i => if i then x else y
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    cases i
    · exact Real.rpow_nonneg (sub_nonneg.mpr hA) _
    · exact ha
  have ht : ∀ i, 0 ≤ t i := by intro i; cases i; exact hy; exact hx
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq.symm
    (fun i _ => hb i) (fun i _ => ht i)
  have he : ((1-A^q)^(1/q))^q = 1-A^q := by
    rw [one_div,Real.rpow_inv_rpow (sub_nonneg.mpr hA) hpq.symm.pos.ne']
  simp only [Fintype.sum_bool,b,t,if_true,Bool.false_eq_true,if_false,he,
    show A^q + (1-A^q) = 1 by ring,Real.one_rpow,one_mul] at hh
  have h₀ := add_nonneg (Real.rpow_nonneg hx p) (Real.rpow_nonneg hy p)
  have h₁ := Real.rpow_le_rpow hz (hle.trans hh) hpq.pos.le
  rwa [one_div,Real.rpow_inv_rpow h₀ hpq.pos.ne'] at h₁

end RareLevels
