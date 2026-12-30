module
public import PriceFrame.Scalar
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Matrix actions and finite-field frequencies

Evaluation on vectors with one nonzero coordinate identifies the
change of Fourier coordinates as the transpose action. For vector
letters over a finite field we construct the coordinate identification
by taking coordinates in the additive dual.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer Matrix

variable {I F : Type} {W X : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup W] [AddCommGroup X]

section Action

variable [Field F] [Module F W]

def evaluate (A : Matrix I I F) (v : I → W) (i : I) := ∑ k, A i k • v k

omit [LinearOrder I] in
theorem evaluate_mul (A B : Matrix I I F) (v : I → W) :
    evaluate (A * B) v = evaluate A (evaluate B v) := by
  funext i
  simp only [evaluate, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [sum_comm]

lemma evaluate_one (v : I → W) : evaluate (1 : Matrix I I F) v = v := by
  funext i
  simp [evaluate, Matrix.one_apply, ite_smul]

def wireEquiv (A : (Matrix I I F)ˣ) : (I → W) ≃+ (I → W) where
  toFun := evaluate A.val
  invFun := evaluate A.inv
  left_inv v := by rw [← evaluate_mul, A.inv_val, evaluate_one]
  right_inv v := by rw [← evaluate_mul, A.val_inv, evaluate_one]
  map_add' a b := by
    funext i
    simp [evaluate, smul_add, sum_add_distrib]

lemma evaluate_single (A : Matrix I I F) (i k : I) (v : W) :
    evaluate A (Pi.single i v) k = A k i • v := by
  rw [evaluate, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj, smul_zero]

end Action

variable [Fintype X] [Fintype W] [Field F] [Fintype F] [Module F W]

omit [Module F W] in
lemma expand (y : X ≃+ (I → W)) (ψ : Dual X) (z : X) :
    ψ z = ∏ k, modes y ψ k (y z k) := by
  have hh : (∑ j, pull (A := fun _ => W) y j (modes y ψ j)) = ψ :=
    (coordinates (A := fun _ => W) y).apply_symm_apply _
  exact (congrArg (fun χ : Dual X => χ z) hh).symm.trans (AddChar.sum_apply _ _ _)

variable (M : (Matrix I I F)ˣ) (x y : X ≃+ (I → W))
    (he : ∀ z, y z = evaluate M.val (x z))

include he in
omit [Fintype F] in
theorem modes_change (ψ : Dual X) (i : I) :
    modes x ψ i = ∑ k, dilate (M.val k i) (modes y ψ k) := by
  apply AddChar.ext
  intro v
  rw [modes_apply, expand y ψ, AddChar.sum_apply, he, x.apply_symm_apply]
  apply prod_congr rfl
  intro k _
  rw [evaluate_single]
  rfl

include he in
theorem matrix_wires : Wires M (dualCoordinates F W) x y := by
  intro ψ d
  funext i
  rw [scalar, modes_change M x y he, map_sum, Finset.sum_apply, Matrix.vecMul_apply, dotProduct]
  apply sum_congr rfl
  intro k _
  rw [dual_dilate]
  rfl

theorem pair_wires (U V : (Matrix I I F)ˣ) :
    Wires (V * U⁻¹) (dualCoordinates F W) (wireEquiv U) (wireEquiv V) := by
  apply matrix_wires
  intro z
  change evaluate V.val z = evaluate (V.val * U.inv) (evaluate U.val z)
  rw [← evaluate_mul, mul_assoc, U.inv_val, mul_one]

end
end PhasePrices.Frame
