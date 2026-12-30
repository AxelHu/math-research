module
public import PriceFrame.Charge
public import PriceFrame.Wiring

@[expose] public section

/-!
# The physical comparison bound from a matrix

The sole analytic invocation is the global interpolation theorem of
PriceTransfer. The projections, information sets, surjectivity and
identification of the slotwise character frequencies have all been
established from the input matrix.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer
open scoped BigOperators

variable {I D F : Type} {J W X : Type*} [LinearOrder I] [Fintype I] [Field F]
    [LinearOrder J] [Fintype J] [AddCommGroup W] [Fintype W] [AddCommGroup X] [Fintype X]
    {M : (Matrix I I F)ˣ} {e : Dual W ≃+ (D → F)} {x y : X ≃+ (I → W)}

section Input

variable (t : I → J) (A : Finset J) (a b : I → W → ℂ)
    (r s : ∀ j, (↥(band t j) → W) → ℂ)
    (hr : ∀ j ∉ A, ∀ z, ‖r j z‖ ≤ 1) (hs : ∀ j ∉ A, ∀ z, ‖s j z‖ ≤ 1)
    (ε : J → ℝ) (h0 : ∀ j, 0 ≤ ε j) (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ i, t i ∈ A → Close (a i) (ε (t i)))
    (hb : ∀ i, t i ∈ A → Close (b i) (ε (t i)))
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d)

include hr hs h0 h1 ha hb hd

/-- The bound for two arbitrary physical bases satisfying the dual
matrix relation. There are no assumptions on the individual unused
slots, only on the joint unused factors. -/
theorem transfer (hw : Wires M e x y) :
    ‖𝔼 z, ∏ j, value t A a r (x z) j * value t A b s (y z) j‖ ≤
      Real.exp (∑ j ∈ A, (4 * slope W d * errRank M (through t j) * ε j ^ 2 -
        costRate / 4 * ∑ i ∈ band t j, deficit (a i) (b i))) := by
  classical
  let P := plan M t A
  let Q := kept P
  let _ : ∀ j, Fintype ((P j).Label D) := fun j => by
    have := Finite.of_surjective _ ((P j).onto e)
    exact Fintype.ofFinite _
  have hQ : ∀ j ∉ A, Q j = ∅ := fun _ hj => blank M t A hj
  have h := canonical_transfer (I := fun j => ↥(Q j)) (W := W)
    (x := grouped Q x) (y := grouped Q y)
    (projections P hw (contains M t A)) (codes P hw (contains M t A))
    (retained Q a) (retained Q b) (residual Q a r A) (residual Q b s A)
    (residual_bound Q a r ha hr) (residual_bound Q b s hb hs)
    ε h0 h1 (retained_close Q hQ a ha) (retained_close Q hQ b hb) hd
  simp only [value_eq Q hQ a r x, value_eq Q hQ b s y] at h
  exact h.trans (Real.exp_le_exp.mpr (exponent_le a b ha hb M d))

/-- The matrix form over a finite field. The letter coordinates
are constructed by additive duality. -/
theorem matrix_transfer [Fintype F] [Module F W] (M : (Matrix I I F)ˣ)
    (he : ∀ z, y z = evaluate M.val (x z)) :
    ‖𝔼 z, ∏ j, value t A a r (x z) j * value t A b s (y z) j‖ ≤
      Real.exp (∑ j ∈ A, (4 * slope W d * errRank M (through t j) * ε j ^ 2 -
        costRate / 4 * ∑ i ∈ band t j, deficit (a i) (b i))) :=
  transfer t A a b r s hr hs ε h0 h1 ha hb hd (matrix_wires M x y he)

end Input

end
end PhasePrices.Frame
