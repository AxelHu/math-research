module
public import CommutingLifts.ChromaticTailCotangent
public import CommutingLifts.ChromaticTailCoordinates
public import CommutingLifts.ChromaticTailEliminate

/-!
# Integral transfer along a bridge
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {x : R} {m n : ℕ}

def step (x : R) (m n : ℕ) :
    Trunc R (n+1) →ₗ[R] ((Fin n → R) × (R ⧸ Ideal.span {x^(m-(n+1))})) :=
  (eliminate (fun i : Fin n => x^(n-i.val)) (Ideal.span {x^(m-(n+1))})).comp
    (coords R (n+1)).toLinearMap

lemma step_onto (x : R) (m n : ℕ) : Function.Surjective (step x m n) :=
  (eliminate_onto _ _).comp (coords R _).surjective

lemma step_kernel (hx : x^m = 0) (hn : n+1 ≤ m) :
    (step x m n).ker = (Ideal.span {relation x m (n+1)}).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
    relation_dvd_iff hx hn]
  change eliminate _ _ (coords R _ p) = 0 ↔ _
  rw [eliminate_principal _ _ _ _ (coords_relation_last x hn)
    (coords_relation_lower x hn)]
  simp only [← map_smul, (coords R (n+1)).injective.eq_iff]

/-- For a child of length t=n+1 we obtain n free summands and a summand
of length m−t. The displayed step map also specifies the grading shifts. -/
def transferEquiv (hx : x^m = 0) (hn : n+1 ≤ m) :
    (Trunc R (n+1) ⧸ Ideal.span {relation x m (n+1)}) ≃ₗ[R]
      ((Fin n → R) × (R ⧸ Ideal.span {x^(m-(n+1))})) :=
  (Submodule.Quotient.restrictScalarsEquiv R
    (Ideal.span {relation x m (n+1)})).symm.trans
    ((Submodule.quotEquivOfEq _ _ (step_kernel hx hn).symm).trans
      ((step x m n).quotKerEquivOfSurjective (step_onto x m n)))

lemma step_monomial (x : R) (m : ℕ) (i : Fin n) (c : R) :
    step x m n (AdjoinRoot.mk _ ((X : R[X])^i.val * C c)) =
      (fun j : Fin n => if j = i then c else 0, 0) := by
  have hi : n ≠ i.val := i.isLt.ne'
  ext j
  · simp only [step, eliminate, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_toLinearMap, coords_mk, coeff_mul_C, coeff_X_pow]
    simp [hi, Fin.val_eq_val]
  · simp only [step, eliminate, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_toLinearMap, coords_mk, coeff_mul_C, coeff_X_pow]
    simp [hi]

lemma step_last (x : R) (m n : ℕ) (c : R) :
    step x m n (AdjoinRoot.mk _ ((X : R[X])^n * C c)) =
      (fun j : Fin n => -(c * x^(n-j.val)), Ideal.Quotient.mk _ c) := by
  ext j
  · simp only [step, eliminate, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_toLinearMap, coords_mk, coeff_mul_C, coeff_X_pow]
    simp [j.isLt.ne]
  · simp only [step, eliminate, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_toLinearMap, coords_mk, coeff_mul_C, coeff_X_pow]
    simp

end ChromaticTail

end
end CommutingLifts
