import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine covering and the information in an absolute probe

A family of affine hyperplanes avoiding the origin and covering
every other point has size at least (q−1) times the dimension.
The proof only needs the polynomial sum lemma for Chevalley--Warning.
-/

namespace PhaseDetection.Search

open Finset MvPolynomial
open scoped Classical

variable {F V I : Type*} [Field F] [Fintype F]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Fintype F] in
private theorem degree_one {J : Type*} [Fintype J] (a : J → F) :
    (1 - ∑ j, C (a j) * (X j : MvPolynomial J F)).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

/-- The affine hyperplanes l_i = 1 cover the punctured vector space. -/
theorem affine_cover (s : Finset I) (l : I → V →ₗ[F] F)
    (cover : ∀ v : V, v ≠ 0 → ∃ i ∈ s, l i v = 1) :
    (Fintype.card F - 1) * Module.finrank F V ≤ s.card := by
  let b := Module.finBasis F V
  let J := Fin (Module.finrank F V)
  let P : I → MvPolynomial J F := fun i => 1 - ∑ j : J, C (l i (b j)) * X j
  let f := ∏ i ∈ s, P i
  have d : f.totalDegree ≤ s.card := by
    apply (totalDegree_finset_prod s P).trans
    calc
      _ ≤ ∑ _i ∈ s, 1 := sum_le_sum (fun i _ => degree_one (fun j : J => l i (b j)))
      _ = s.card := by simp
  have zero : eval (0 : J → F) f = 1 := by simp [f, P]
  have at_other (x : J → F) (hx : x ≠ 0) : eval x f = 0 := by
    let v := b.equivFun.symm x
    have hv : v ≠ 0 := fun h => hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi, he⟩ := cover v hv
    have exp : ∑ j : J, x j • b j = v := by
      simpa only [v, LinearEquiv.apply_symm_apply] using b.sum_equivFun (b.equivFun.symm x)
    rw [← exp, map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    rw [show f = ∏ i ∈ s, P i from rfl, map_prod]
    apply prod_eq_zero hi
    simp [P, mul_comm, he]
  by_contra! h
  have low : f.totalDegree < (Fintype.card F - 1) * Fintype.card J := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt d h
  have total := f.sum_eval_eq_zero low
  rw [sum_eq_single_of_mem 0 (mem_univ _) (fun x _ hx => at_other x hx), zero] at total
  exact one_ne_zero total

end PhaseDetection.Search
