module
public import CommutingLifts.SelectionLayer
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Recovering all coefficients in a layer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

private theorem coefficient_family (s : Finset (YExp n)) (c : ↥s → R)
    (hc : ∑ m : ↥s, monomial m.val (c m) = (0 : YPoly n R)) (q : ↥s) : c q = 0 := by
  have h := congrArg (fun P : YPoly n R => P.coeff q.val) hc
  simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using h

set_option maxHeartbeats 520000 in
theorem recover_layer [IsDomain R] (b : Layer n l d) (c : b.Mode e → R) (a : YPoly n R)
    (ha : a ≠ 0)
    (hc : ∀ i ∈ zerosAt b.x b.w,
      (∑ r : b.Mode e, c r • (a * X i ^ r.1.val * monomial r.2.val 1)) = 0) :
    c = 0 := by
  let z := zerosAt b.x b.w
  let Y : Fin z.card → YPoly n R := fun j => X (z.equivFin.symm j).val
  have hi : Function.Injective Y :=
    X_injective.comp (Subtype.val_injective.comp z.equivFin.symm.injective)
  let v : Fin z.card → YPoly n R := fun k =>
    ∑ m : ↥(finish n e (score b.x b.w + k)), monomial m.val (c ⟨k,m⟩)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi
    intro j
    let i := z.equivFin.symm j
    apply mul_left_cancel₀ ha
    rw [mul_zero, ← hc i.val i.property]
    rw [Finset.mul_sum, Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    dsimp only [v]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp only [Y, i]
    rw [MvPolynomial.smul_eq_C_mul]
    rw [mul_left_comm (C _), C_mul_monomial, mul_one, mul_assoc]
  funext r
  exact coefficient_family _ (fun m => c ⟨r.1,m⟩) (congrFun hv r.1) r.2

end Plane

end
end CommutingLifts
