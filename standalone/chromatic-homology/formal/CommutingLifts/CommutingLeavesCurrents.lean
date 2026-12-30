module
public import CommutingLifts.CommutingLeavesAssembly

/-!
# First adjoint homology of any Lie algebra after arbitrary base change
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L]

variable (A L) in
def coeffBracket : A ⊗[R] D R L →ₗ[R] A ⊗[R] L :=
  TensorProduct.map LinearMap.id (beta R L)

/-- The coefficient module is A ⊗ L. The kernel is taken after tensoring. -/
abbrev WithCoeff (A L : Type*) [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] :=
  LinearMap.ker (coeffBracket R A L)

theorem first_bracket (d : D R (A ⊗[R] L)) :
    coeffBracket R A L (first R A L d) = beta R (A ⊗[R] L) d := by
  induction d using D_induction R with
  | step a b x y => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

variable (A L) in
def cycles : Adjoint R (A ⊗[R] L) →ₗ[R] WithCoeff R A L × P R A L :=
  let inc := (Adjoint R (A ⊗[R] L)).subtype
  let f := ((first R A L).comp inc).codRestrict (WithCoeff R A L) (by
    intro d
    exact (first_bracket R d.val).trans d.property)
  f.prod ((second R A L).comp inc)

theorem cycles_coe (d : Adjoint R (A ⊗[R] L)) :
    ((cycles R A L d).1.val, (cycles R A L d).2) = directedEquiv R A L d.val := rfl

theorem cycles_bijective : Function.Bijective (cycles R A L) := by
  constructor
  · intro d e he
    apply Subtype.ext
    apply (directedEquiv R A L).injective
    rw [← cycles_coe, ← cycles_coe, he]
  · rintro ⟨d,p⟩
    let v := place R A L d.val + residueMap R A L p
    have hd : first R A L v = d.val := by rw [show v = _ from rfl, map_add, first_place,
      first_residue, add_zero]
    have hp : second R A L v = p := by rw [show v = _ from rfl, map_add, second_place,
      second_residue, zero_add]
    have hv : v ∈ Adjoint R (A ⊗[R] L) := by
      rw [LinearMap.mem_ker, ← first_bracket, hd]
      exact d.property
    exact ⟨⟨v,hv⟩,Prod.ext (Subtype.ext hd) hp⟩

variable (A L) in
/-- No freeness, flatness, grading or restriction on the characteristic. -/
def adjointEquiv : Adjoint R (A ⊗[R] L) ≃ₗ[R] WithCoeff R A L × P R A L :=
  LinearEquiv.ofBijective (cycles R A L) (cycles_bijective R)

theorem adjointEquiv_apply (d : Adjoint R (A ⊗[R] L)) :
    ((adjointEquiv R A L d).1.val, (adjointEquiv R A L d).2) = directedEquiv R A L d.val :=
  cycles_coe R d

end Current

end CommutingLeaves

end
end CommutingLifts
