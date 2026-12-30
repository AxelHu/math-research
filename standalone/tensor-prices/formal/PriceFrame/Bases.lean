module
public import PriceFrame.Transfer

@[expose] public section

/-!
# Two arbitrary matrices acting on a common space of vector letters

The cost is the rank of the row differences of the two given bases.
This formulation removes every choice of character coordinates.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer
open scoped BigOperators

variable {I F : Type} {J W : Type*} [LinearOrder I] [Fintype I] [Field F]
    [LinearOrder J] [Fintype J] [AddCommGroup W] [Fintype W]

theorem normalized_rank (U V : (Matrix I I F)ˣ) (S : Finset I) :
    errRank (V * U⁻¹) S = (rows (V.val - U.val) S).rank := by
  have h : (V * U⁻¹).val - 1 = (V.val - U.val) * U.inv := by
    rw [sub_mul, U.val_inv]
    rfl
  have he : rows ((V * U⁻¹).val - 1) S = rows (V.val - U.val) S * U.inv := by
    rw [h, rows, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
    rfl
  rw [errRank, he]
  apply Matrix.rank_mul_eq_left_of_isUnit_det
  exact (show IsUnit U.inv from U⁻¹.isUnit).map (Matrix.detMonoidHom)

variable [Fintype F] [Module F W]

theorem two_bases (U V : (Matrix I I F)ˣ) (t : I → J) (A : Finset J)
    (a b : I → W → ℂ) (r s : ∀ j, (↥(band t j) → W) → ℂ)
    (hr : ∀ j ∉ A, ∀ z, ‖r j z‖ ≤ 1) (hs : ∀ j ∉ A, ∀ z, ‖s j z‖ ≤ 1)
    (ε : J → ℝ) (h0 : ∀ j, 0 ≤ ε j) (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ i, t i ∈ A → Close (a i) (ε (t i)))
    (hb : ∀ i, t i ∈ A → Close (b i) (ε (t i)))
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d) :
    ‖𝔼 z, ∏ j, value t A a r (evaluate U.val z) j * value t A b s (evaluate V.val z) j‖ ≤
      Real.exp (∑ j ∈ A, (4 * slope W d * (rows (V.val - U.val) (through t j)).rank * ε j ^ 2 -
        costRate / 4 * ∑ i ∈ band t j, deficit (a i) (b i))) := by
  have h := transfer t A a b r s hr hs ε h0 h1 ha hb hd (pair_wires U V)
  simp only [normalized_rank] at h
  exact h

end
end PhasePrices.Frame
