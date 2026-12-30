module

public import PriceRecordArity.Original

/-! Normalization and the coefficient formula for the original state.
The matrix product here is a regrouping of the independent local gates. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {J A B C D : Type*} [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : A → J → C} {s : B → J → D} {f : A → UnitAddCircle} {g : B → UnitAddCircle}
  {M N : J → Gate C D}

theorem diagonal_norm [Nonempty A] (hr : Function.Injective r) (f : A → UnitAddCircle) :
    (∑ p, ∑ q, ‖(scale A • diagonal r f) p q‖^2) = 1 := by
  have hz (p : J → C) (hp : p ∉ univ.image r) (q : J → C) : diagonal r f p q = 0 := by
    exact sum_eq_zero fun x _ => ite_eq_right fun he => hp (mem_image.mpr ⟨x,mem_univ _,he.1⟩)
  have ha (x : A) : (∑ q, ‖(scale A • diagonal r f) (r x) q‖^2) =
      (Fintype.card A : ℝ)⁻¹ := by
    rw [sum_eq_single_of_mem (r x) (mem_univ _)]
    · simp [Matrix.smul_apply,diagonal_at hr,scale,wave,inv_pow,Real.sq_sqrt]
    · intro q _ hq
      simp [Matrix.smul_apply,diagonal_at hr,Ne.symm hq]
  rw [← sum_subset (subset_univ (univ.image r)),sum_image hr.injOn]
  · simp only [ha,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · intro p _ hp
    simp [Matrix.smul_apply,hz p hp]

theorem diagonal_action (r : A → J → C) (f : A → UnitAddCircle)
    (M N : J → Gate C D) (p q : J → D) :
    ((tensor M).M * (scale A • diagonal r f) * (tensor N).Mᵀ) p q =
      ∑ x, scale A * wave (f x) * ∏ j, (M j).M (p j) (r x j) * (N j).M (q j) (r x j) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,diagonal,
    Matrix.of_apply,smul_eq_mul,mul_sum,sum_mul]
  simp_rw [sum_comm (β := ℂ) (s := (univ : Finset (J → C))) (t := (univ : Finset A))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (r x) (mem_univ _),sum_eq_single_of_mem (r x) (mem_univ _)]
  · simp only [and_self,ite_true,tensor,Matrix.of_apply,prod_mul_distrib]
    ac_rfl
  · intro v _ hv
    simp [Ne.symm hv]
  · intro v _ hv
    simp [Ne.symm hv]

end PhasePrices.RecordArity
