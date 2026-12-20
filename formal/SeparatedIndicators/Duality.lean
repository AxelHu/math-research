import SeparatedIndicators.Matrix

/-!
A sharp support certificate for arbitrary finite nonnegative load matrices.
The columns are membership patterns, rows are receiving labels, and the
matrices can range over any finite family of priority assignments.
-/

noncomputable section
namespace SeparatedIndicators
open Finset

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] {p q P : ℝ}

theorem gradient_bound (hpq : p.HolderConjugate q) {A : κ → ι → ℝ}
    (hA : ∀ j i, 0 ≤ A j i) {x z : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    ∑ i, z i*gradient q A x i ≤ (expense q A x)^p⁻¹ * (expense q A z)^q⁻¹ := by
  let v := fun j => (row A x j)^(q-1)
  have hv (j) : 0 ≤ v j := Real.rpow_nonneg (row_nonneg hA hx j) _
  have hw (j) := row_nonneg hA hz j
  have hu := Real.inner_le_Lp_mul_Lq univ v (row A z) hpq
  simp only [one_div,abs_of_nonneg (hv _),abs_of_nonneg (hw _)] at hu
  have he : ∑ j, (v j)^p = expense q A x := by
    apply sum_congr rfl
    intro j _
    have hh : (q-1)*p = q := by
      rw [← hpq.symm.div_conj_eq_sub_one,div_mul_cancel₀ _ hpq.ne_zero]
    rw [show v j = (row A x j)^(q-1) from rfl,
      ← Real.rpow_mul (row_nonneg hA hx j),hh]
  rw [gradient_dot]
  rw [he] at hu
  refine le_trans (le_of_eq ?_) hu
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem controls_iff (hpq : p.HolderConjugate q) (hP : 0 ≤ P)
    {A : α → κ → ι → ℝ} (hA : ∀ a j i, 0 ≤ A a j i)
    {c x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hl : ∑ i, x i*c i = P)
    (hb : ∀ a, expense q (A a) x ≤ P) :
    controls p q P A c ↔
    ∃ (δ : Type) (_ : Fintype δ) (π : δ → ℝ) (a : δ → α),
      (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j, expense q (A (a j)) x = P) ∧
      ∀ i, c i ≤ ∑ j, π j*gradient q (A (a j)) x i := by
  refine ⟨necessary_support hpq hP hA hx hl hb,?_⟩
  rintro ⟨δ,inst,π,a,hπ,hp,ht,hg⟩ z hz
  let R := fun j => P^p⁻¹ * (expense q (A (a j)) z)^q⁻¹
  have hn : (univ : Finset δ).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hp
    exact zero_ne_one hp
  obtain ⟨j,_,hj⟩ := univ.exists_max_image R hn
  refine ⟨a j,?_⟩
  calc
    _ ≤ ∑ i, z i * ∑ k, π k*gradient q (A (a k)) x i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hz i)
    _ = ∑ k, π k * ∑ i, z i*gradient q (A (a k)) x i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ k, π k*R j := by
      apply sum_le_sum
      intro k hk
      have hu := gradient_bound hpq (hA (a k)) hx hz
      rw [ht] at hu
      exact mul_le_mul_of_nonneg_left (hu.trans (hj k hk)) (hπ k)
    _ = _ := by rw [← sum_mul,hp,one_mul]

end SeparatedIndicators
