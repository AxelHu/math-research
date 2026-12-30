module
public import CommutingLifts.ChromaticTailTransfer
public import Mathlib.Data.ZMod.QuotientRing

/-!
# The additive groups of a scaled last relation over a truncated ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

lemma diagonal_zero (R : Type*) [CommRing R] (n : ℕ) :
    diagonal (0 : R) (n+1) = X^n := by
  have hz := diagonal_factor (x := (0 : R)) (m := n+1) (by simp)
  rw [map_zero, sub_zero, pow_succ'] at hz
  exact (monic_X (R := R)).isRegular.left hz

lemma relation_zero (R : Type*) [CommRing R] (n : ℕ) :
    relation (0 : R) (n+1) (n+1) = Y R (n+1)^n := by
  rw [relation, diagonal_zero, map_pow, AdjoinRoot.mk_X]
  rfl

lemma last_multiple (p : Trunc R (n+1)) :
    Y R (n+1)^n ∣ p ↔ ∃ a : R, p = a • Y R (n+1)^n := by
  simpa only [relation_zero] using
    (relation_dvd_iff (x := (0 : R)) (m := n+1) (by simp) le_rfl p)

lemma scaled_multiple (s : R) (p : Trunc R (n+1)) :
    (s • Y R (n+1)^n) ∣ p ↔ ∃ c : R, p = c • (s • Y R (n+1)^n) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨c, hc⟩ := (last_multiple (Y R (n+1)^n * q)).mp (dvd_mul_right _ _)
    exact ⟨c, by rw [smul_mul_assoc, hc, smul_comm]⟩
  · rintro ⟨c, rfl⟩
    rw [Algebra.smul_def c]
    exact dvd_mul_left _ _

variable [Nontrivial R]

lemma coords_top (i : Fin (n+1)) :
    coords R _ (Y R (n+1)^n) i = if i.val = n then 1 else 0 := by
  rw [← relation_zero, relation, diagonal_zero, coords_mk, coeff_X_pow]

def reduceLast (s : R) (n : ℕ) :
    Trunc R (n+1) →ₗ[R] ((Fin n → R) × (R ⧸ Ideal.span {s})) :=
  (eliminate (fun _ => 0) (Ideal.span {s})).comp (coords R (n+1)).toLinearMap

lemma reduceLast_onto (s : R) (n : ℕ) : Function.Surjective (reduceLast s n) :=
  (eliminate_onto _ _).comp (coords R _).surjective

lemma reduceLast_kernel (s : R) (n : ℕ) :
    (reduceLast s n).ker = (Ideal.span {s • Y R (n+1)^n}).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
    scaled_multiple]
  change eliminate _ _ (coords R _ p) = 0 ↔ _
  have hh : coords R _ (s • Y R (n+1)^n) (Fin.last n) = s := by
    simp [coords_top]
  have hl : ∀ i : Fin n, coords R _ (s • Y R (n+1)^n) i.castSucc = s * 0 := by
    intro i
    simp [coords_top, i.isLt.ne]
  rw [eliminate_principal _ _ _ _ hh hl]
  simp only [← map_smul, (coords R (n+1)).injective.eq_iff]

def scaledTopEquiv (s : R) (n : ℕ) :
    (Trunc R (n+1) ⧸ Ideal.span {s • Y R (n+1)^n}) ≃ₗ[R]
      ((Fin n → R) × (R ⧸ Ideal.span {s})) :=
  (Submodule.Quotient.restrictScalarsEquiv R
    (Ideal.span {s • Y R (n+1)^n})).symm.trans
    ((Submodule.quotEquivOfEq _ _ (reduceLast_kernel s n).symm).trans
      ((reduceLast s n).quotKerEquivOfSurjective (reduceLast_onto s n)))

/-- The integral diagonal conormal of Z[x]/x^(n+1). -/
def terminalGroup (n : ℕ) :
    (edge (Y ℤ (n+1)) (n+1)).Cotangent ≃+ ((Fin n → ℤ) × ZMod (n+1)) := by
  refine (terminalEquiv (Y_nil ℤ (n+1))).symm.toAddEquiv.trans ?_
  have he : ((n+1 : ℕ) : Trunc ℤ (n+1)) * (Y ℤ (n+1))^(n+1-1) =
      ((n+1 : ℕ) : ℤ) • Y ℤ (n+1)^n := by
    rw [Algebra.smul_def, map_natCast, Nat.add_sub_cancel]
  rw [he]
  exact (scaledTopEquiv ((n+1 : ℕ) : ℤ) n).toAddEquiv.trans
    ((AddEquiv.refl _).prodCongr (Int.quotientSpanNatEquivZMod (n+1)).toAddEquiv)

end ChromaticTail

end
end CommutingLifts
