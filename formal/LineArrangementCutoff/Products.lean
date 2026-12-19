import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Finset Module

/-! Nonzero products of square-zero elements force large homogeneous layers. -/

namespace LineArrangementCutoff

variable {ι K A : Type*} [DecidableEq ι] [Field K] [CommRing A] [Algebra K A]

/-- A repeated index annihilates the product of two subproducts. -/
theorem collision (x : ι → A) {S T : Finset ι} {a : ι}
    (hS : a ∈ S) (hT : a ∈ T) (ha : x a ^ 2 = 0) :
    (∏ j ∈ S, x j) * (∏ j ∈ T, x j) = 0 := by
  rw [← S.prod_erase_mul x hS, ← T.prod_erase_mul x hT,
    mul_mul_mul_comm, ← pow_two, ha, mul_zero]

/-- Multiplication by the complementary product singles out exactly one
coefficient among subproducts of the same length. -/
theorem complementary_product {s : Finset ι} (x : ι → A)
    (hsq : ∀ a ∈ s, x a ^ 2 = 0) {i : ℕ} (S T : ↥(s.powersetCard i)) :
    (∏ j ∈ T.val, x j) * (∏ j ∈ s \ S.val, x j) =
      if T = S then ∏ j ∈ s, x j else 0 := by
  obtain ⟨hsS, hS⟩ := mem_powersetCard.mp S.property
  obtain ⟨hsT, hT⟩ := mem_powersetCard.mp T.property
  split
  next h =>
    subst T
    rw [mul_comm, prod_sdiff hsS]
  next h =>
    have hn : ¬ T.val ⊆ S.val := by
      intro hsub
      exact h (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [hS, hT])))
    obtain ⟨a, ha, hna⟩ := not_subset.mp hn
    exact collision x ha (mem_sdiff.mpr ⟨hsT ha, hna⟩) (hsq a (hsT ha))

/-- No grading or finite-dimensionality assumption on the ambient algebra is
needed for linear independence. -/
theorem subproducts_independent (K : Type*) [Field K] [Algebra K A]
    {s : Finset ι} (x : ι → A) (hsq : ∀ a ∈ s, x a ^ 2 = 0)
    (hne : (∏ j ∈ s, x j) ≠ 0) (i : ℕ) :
    LinearIndependent K (fun T : ↥(s.powersetCard i) => ∏ j ∈ T.val, x j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h S
  have hmul := congrArg (fun z : A => z * (∏ j ∈ s \ S.val, x j)) h
  dsimp only at hmul
  rw [zero_mul, sum_mul] at hmul
  simp_rw [smul_mul_assoc, complementary_product x hsq S] at hmul
  simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true] at hmul
  exact (smul_eq_zero.mp hmul).resolve_right hne

/-- In particular this applies with V equal to the degree-i component of a
graded algebra and x taking values in the degree-one component. -/
theorem layer_bound {s : Finset ι} (x : ι → A)
    (hsq : ∀ a ∈ s, x a ^ 2 = 0) (hne : (∏ j ∈ s, x j) ≠ 0)
    (i : ℕ) (V : Submodule K A) [Module.Finite K V]
    (hV : ∀ T ∈ s.powersetCard i, (∏ j ∈ T, x j) ∈ V) :
    s.card.choose i ≤ finrank K V := by
  let v : ↥(s.powersetCard i) → V :=
    fun T => ⟨∏ j ∈ T.val, x j, hV T.val T.property⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp V.subtype
    exact subproducts_independent K x hsq hne i
  simpa only [Fintype.card_coe, card_powersetCard] using hv.fintype_card_le_finrank

/-- A layer smaller than i+1 kills every product with i+1 factors. -/
theorem cutoff {s : Finset ι} (x : ι → A) (hsq : ∀ a ∈ s, x a ^ 2 = 0)
    (i : ℕ) (hsize : s.card = i + 1) (V : Submodule K A) [Module.Finite K V]
    (hV : ∀ T ∈ s.powersetCard i, (∏ j ∈ T, x j) ∈ V)
    (hsmall : finrank K V < i + 1) :
    (∏ j ∈ s, x j) = 0 := by
  by_contra hne
  have h := layer_bound x hsq hne i V hV
  rw [hsize, Nat.choose_succ_self_right] at h
  exact (not_lt_of_ge h) hsmall

end LineArrangementCutoff
