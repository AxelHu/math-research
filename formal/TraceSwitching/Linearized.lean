import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Finite-field linearized coordinates and the raw trace identity
used before grouping exponents in the manuscript. -/

noncomputable section
open Finset Module Function

namespace TraceSwitching.Linearized

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype K] [Finite E] [FiniteDimensional K E]

def frob (j : ℕ) : E→ₗ[K] E :=
  (FiniteField.frobeniusAlgHom K E ^ j).toLinearMap

omit [Finite E] [FiniteDimensional K E] in
theorem frob_apply (j : ℕ) (x : E) : frob (K:=K) j x=x^(Fintype.card K^j) := by
  simp only [frob,AlgHom.toLinearMap_apply,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]

def encode (a : Fin (finrank K E)→E) : E→ₗ[K] E :=
  ∑ j,a j • frob j.val

omit [Finite E] [FiniteDimensional K E] in
omit [Finite E] [FiniteDimensional K E] in
theorem encode_apply (a : Fin (finrank K E)→E) (x : E) :
    encode a x=∑ j,a j*x^(Fintype.card K^j.val) := by
  simp only [encode,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,frob_apply]

/-- Every linear map has unique coefficients in the Frobenius
basis, without assuming that the base field is prime. -/
theorem unique_coordinates (L : E→ₗ[K] E) :
    ∃! a : Fin (finrank K E)→E,encode a=L := by
  let q := fun j : Fin (finrank K E) => frob (K:=K) (E:=E) j.val
  have li : LinearIndependent E q :=
    (linearIndependent_algHom_toLinearMap K E E).comp _
      (FiniteField.bijective_frobeniusAlgHom_pow K E).1
  let M := Fintype.linearCombination E q
  have inj := linearIndependent_iff_injective_fintypeLinearCombination.mp li
  have e (a : Fin (finrank K E)→E) : M a=encode a := by
    rw [Fintype.linearCombination_apply]
    rfl
  have dims : finrank E (Fin (finrank K E)→E)=finrank E (E→ₗ[K] E) :=
    ((Module.finBasis K E).constr E).finrank_eq
  have sur : Surjective M := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  obtain ⟨a,h⟩ := sur L
  refine ⟨a,(e a).symm.trans h,fun b bL => ?_⟩
  exact inj ((e b).trans (bL.trans h.symm))

omit [FiniteDimensional K E] in
theorem trace_expand (a : Fin (finrank K E)→E) (x : E) :
    algebraMap K E (Algebra.trace K E (encode a x/x)) =
      ∑ j : Fin (finrank K E),∑ i : Fin (finrank K E),
        (a i)^(Fintype.card K^j.val)*x^(Fintype.card K^(i.val+j.val))/x^(Fintype.card K^j.val) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,Finset.sum_range]
  apply sum_congr rfl
  intro j _
  rw [Nat.card_eq_fintype_card]
  have h := map_sum (frob (K:=K) (E:=E) j.val)
      (fun i : Fin (finrank K E) => (a i*x^(Fintype.card K^i.val))/x) univ
  simp only [frob_apply] at h
  rw [encode_apply,sum_div,h]
  simp only [div_pow,mul_pow,←pow_mul,←pow_add]

omit [Finite E] [FiniteDimensional K E] in
/-- If a trace value is missing, the corresponding quotient function
raised to q−1 is exactly one at every nonzero field point. -/
theorem missing_trace_power (a : Fin (finrank K E)→E) (b : K)
    (avoid : ∀ x : E,x≠0 → Algebra.trace K E (encode a x/x)≠b)
    {x : E} (hx : x≠0) :
    (Algebra.trace K E (encode a x/x)-b)^(Fintype.card K-1)=1 :=
  FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr (avoid x hx))

end TraceSwitching.Linearized
