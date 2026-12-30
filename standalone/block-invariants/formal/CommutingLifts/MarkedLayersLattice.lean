module
public import CommutingLifts.MarkedLayersCyclic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Integral cancellation and the sharp common denominator of a triangular marking table
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

open Matrix

namespace Table

variable {S A : Type*} [DecidableEq S] [Fintype S] [LinearOrder A] [Fintype A]
variable {level : S → A} {T : Matrix S S ℤ}

theorem index (p : ℤ) (e : A → ℕ) (ht : T.BlockTriangular level)
    (diag : ∀ a, (T.toSquareBlock level a).det = p ^ e a) :
    T.det = p ^ (∑ a, e a) := by
  rw [ht.det_fintype]
  simp_rw [diag]
  exact prod_pow_eq_pow_sum _ _ _

/-- The equalities here are equalities of lifted Brauer characters in
the bases of simple characters, and never just congruences. -/
theorem detect (ht : T.BlockTriangular level)
    (diag : ∀ a, (T.toSquareBlock level a).det ≠ 0) :
    Function.Injective T.mulVec := by
  have h : T.det ≠ 0 := by
    rw [ht.det_fintype]
    exact prod_ne_zero_iff.mpr fun a _ => diag a
  intro x y e
  have r := congrArg T.adjugate.mulVec e
  rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    smul_mulVec, one_mulVec] at r
  exact smul_right_injective (S → ℤ) h r

theorem correction {N : Matrix S S ℤ} (hn : N.StrictBlockTriangular level) :
    IsUnit (1+N) := by
  have hb : (1+N).BlockTriangular level := by
    intro i j h
    have ne : i ≠ j := by rintro rfl; exact (lt_irrefl _ h)
    simp [hn h.le, ne]
  have hd (a : A) : (1+N).toSquareBlock level a = 1 := by
    ext i j
    have hh : level j.val ≤ level i.val := by rw [i.property, j.property]
    change (1+N) i.val j.val = _
    simp [hn hh, Matrix.one_apply, Subtype.val_inj]
  rw [isUnit_iff_isUnit_det, hb.det_fintype]
  simp [hd]

/-- D denotes the Cartan blocks. F scales by the orders of the inner
automorphism groups. A divisibility bound on the upper blocks gives
the factorization below without dividing by a Cartan determinant. -/
theorem clear (D F N V : Matrix S S ℤ) (m : ℤ)
    (hn : N.StrictBlockTriangular level)
    (step : T * F = D * F * (1+N)) (localLift : D * F * V = m • 1) :
    ∃ W : Matrix S S ℤ, T * W = m • 1 := by
  obtain ⟨u, hu⟩ := correction hn
  refine ⟨F * ((↑(u⁻¹) : Matrix S S ℤ) * V), ?_⟩
  rw [← Matrix.mul_assoc, step, ← hu, ← Matrix.mul_assoc, Matrix.mul_assoc (D*F),
    Units.mul_inv, mul_one, localLift]

def clears (T : Matrix S S ℤ) (m : ℤ) := ∀ y, ∃ x, T *ᵥ x = m • y

theorem exact_denominator (m : ℤ) (lift : ∃ W : Matrix S S ℤ, T * W = m • 1)
    (d : (S → ℤ) →ₗ[ℤ] ℤ) (restrict : ∀ x, m ∣ d (T *ᵥ x))
    (one : ∃ y, d y = 1) (n : ℤ) : clears T n ↔ m ∣ n := by
  constructor
  · intro hn
    obtain ⟨y, hy⟩ := one
    obtain ⟨x, hx⟩ := hn y
    have hh := restrict x
    rwa [hx, map_smul, hy, smul_eq_mul, mul_one] at hh
  rintro ⟨a,rfl⟩ y
  obtain ⟨W, hW⟩ := lift
  refine ⟨W *ᵥ (a • y), ?_⟩
  rw [mulVec_mulVec, hW, smul_mulVec, one_mulVec, mul_smul]

end Table

end MarkedLayers

end
end CommutingLifts
