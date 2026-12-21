import ProfileRigidity.Descent
import ProfileRigidity.Reduction

/-!
# From segment rows to vanishing reduced coefficients

This file joins the two algebraic steps in Sections 6 and 7 of paper 317.
The analytic construction of a common character and column, and the passage
from a relation on the segments to a relation of measures, are inputs.
-/

namespace ProfileRigidity

variable {ι M : Type*} [AddCommGroup M]

/-- Algebraic data supplied by a successful segment argument. A single
embedding and column must work for the entire set of rows. The embedding
may depend on the distributional relation that supplied this witness.
The last condition encodes recovery by summing segments and taking densities. -/
def SegmentWitness (R S : Type*) [CommRing R] [CommRing S] [Module R M]
    (x : ι → M) (I : Finset ι) : Prop :=
  ∃ (φ : R →+* S) (rows : Set (ι → R)) (b : ι → S),
    Function.Injective φ ∧ (∃ i ∈ I, b i ≠ 0) ∧
    (∀ row ∈ rows, ∑ i ∈ I, φ (row i) * b i = 0) ∧
    (∀ d : ι → R, (∀ row ∈ rows, ∑ i ∈ I, row i * d i = 0) →
      ∑ i ∈ I, d i • x i = 0)

variable {R S : Type*} [CommRing R] [CommRing S] [Module R M] {x : ι → M}

/-- One deterministic relation over the original domain. No enumeration
or finite bound on the rows is needed. -/
theorem SegmentWitness.fixedRelation [IsDomain R] [IsDomain S] {I : Finset ι}
    (h : SegmentWitness R S x I) :
    ∃ d : ι → R, (∃ i ∈ I, d i ≠ 0) ∧ ∑ i ∈ I, d i • x i = 0 := by
  obtain ⟨φ, rows, b, hφ, hb, hrows, recover⟩ := h
  obtain ⟨d, hd, hkill⟩ := descendCommonKernelOn φ hφ (fun row : rows => row.val)
    I b hb (fun row => hrows row.val row.property)
  exact ⟨d, hd, recover d fun row hr => hkill ⟨row, hr⟩⟩

variable {E N : Type*} [AddCommGroup E] [Module R E] [AddCommGroup N] [Module R N]
  [Fintype ι]

/-- Bilinear regrouping of the scaled relation. It applies to every family
satisfying the same expansion, including any later restriction that preserves
those identities. -/
theorem regroup (I : Finset ι) (d : R) (a : ι → ι → R)
    (hexp : ∀ j, d • x j = ∑ i ∈ I, a j i • x i)
    (P : E →ₗ[R] M →ₗ[R] N) (α : ι → E) :
    (∑ i ∈ I, P (∑ j, a j i • α j) (x i)) = d • ∑ j, P (α j) (x j) := by
  calc
    _ = ∑ i ∈ I, ∑ j, a j i • P (α j) (x i) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i ∈ I, a j i • P (α j) (x i) := Finset.sum_comm
    _ = ∑ j, P (α j) (∑ i ∈ I, a j i • x i) := by
      simp only [map_sum, map_smul]
    _ = _ := by
      simp only [← hexp, map_smul, Finset.smul_sum]

/-- Section 7, with the fixed-relation implication of Section 6 as input.
The submodule `C` represents the allowed right sides, such as random scalar
multiples of Lebesgue measure. In particular the right side may be zero. -/
theorem ColumnReduction.cancel (B : ColumnReduction R x) (P : E →ₗ[R] M →ₗ[R] N)
    (C : Submodule R N) (α : ι → E) (hα : (∑ j, P (α j) (x j)) ∈ C)
    (detect : ∀ V : ι → E, (∃ i ∈ B.basis, V i ≠ 0) →
      (∑ i ∈ B.basis, P (V i) (x i)) ∈ C →
      ∃ d : ι → R, (∃ i ∈ B.basis, d i ≠ 0) ∧ ∑ i ∈ B.basis, d i • x i = 0) :
    ∀ i ∈ B.basis, ∑ j, B.coeff j i • α j = 0 := by
  let V (i : ι) := ∑ j, B.coeff j i • α j
  have hV : (∑ i ∈ B.basis, P (V i) (x i)) ∈ C := by
    rw [show (∑ i ∈ B.basis, P (V i) (x i)) = B.den • ∑ j, P (α j) (x j) from
      regroup B.basis B.den B.coeff B.expand P α]
    exact C.smul_mem B.den hα
  intro i hi
  by_contra hn
  obtain ⟨d, ⟨k, hk, hdk⟩, hd⟩ := detect V ⟨i, hi, hn⟩ hV
  exact hdk (linearIndepOn_finset_iff.mp B.independent d hd k hk)

/-- Combined conclusion with segment witnesses as the only detection input.
The same reduction works for every admissible original relation. Only
nonempty subfamilies with a nonzero coefficient require witnesses. -/
theorem existsReductionWithCancellation [IsDomain R] [IsDomain S] (x : ι → M)
    (P : E →ₗ[R] M →ₗ[R] N) (C : Submodule R N)
    (hseg : ∀ I : Finset ι, I.Nonempty → ∀ V : ι → E, (∃ i ∈ I, V i ≠ 0) →
      (∑ i ∈ I, P (V i) (x i)) ∈ C → SegmentWitness R S x I) :
    ∃ B : ColumnReduction R x, ∀ α : ι → E, (∑ j, P (α j) (x j)) ∈ C →
      ∀ i ∈ B.basis, ∑ j, B.coeff j i • α j = 0 := by
  obtain ⟨B⟩ := existsColumnReduction R x
  refine ⟨B, fun α hα => B.cancel P C α hα ?_⟩
  intro V hV hrel
  obtain ⟨i, hi, hne⟩ := hV
  exact (hseg B.basis ⟨i, hi⟩ V ⟨i, hi, hne⟩ hrel).fixedRelation

end ProfileRigidity
