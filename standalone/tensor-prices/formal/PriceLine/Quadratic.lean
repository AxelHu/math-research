module

public import PriceLine.Weyl
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# One transported product suffices for quadratic readings

Five distinct readings supply the five coefficients of the square of
a quadratic by Vandermonde inversion. Any two distinct readings, not
necessarily among those five, supply a product whose missing component
is the square of their parameter difference.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Matrix

variable {K : Type*} [Field K]

def reading (t x y z : K) := x+t*y+t^2*z

def squares (x y z : K) : Fin 5 → K :=
  ![x^2,2*x*y,y^2+2*x*z,2*y*z,z^2]

def combination (s t : K) : Fin 5 → K :=
  ![2,s+t,s^2+t^2,s*t*(s+t),2*s^2*t^2]

theorem square_table (r : Fin 5 → K) (x y z : K) :
    (vandermonde r).mulVec (squares x y z) =
      fun i => (reading (r i) x y z)^2 := by
  funext i
  simp [mulVec,dotProduct,vandermonde_apply,Fin.sum_univ_five,squares,reading]
  ring

theorem cross_identity (s t x y z : K) :
    combination s t ⬝ᵥ squares x y z =
      (s-t)^2*y^2 + 2 * reading s x y z * reading t x y z := by
  simp [dotProduct,Fin.sum_univ_five,combination,squares,reading]
  ring

/-- A fixed list of local gates and one traveling gate work for all
words. In odd characteristic the displayed traveling coefficient is
nonzero, while in characteristic two it vanishes. -/
theorem isolate_square {r : Fin 5 → K} (hr : Function.Injective r)
    {s t : K} (hst : s ≠ t) :
    ∃ u : Fin 5 → K, ∀ x y z : K,
      y^2 = (∑ i, u i * (reading (r i) x y z)^2) +
        (-2 * ((s-t)^2)⁻¹) * reading s x y z * reading t x y z := by
  let M := vandermonde r
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hr)
  let a := vecMul (combination s t) M⁻¹
  refine ⟨fun i => ((s-t)^2)⁻¹ * a i,fun x y z => ?_⟩
  have he : (∑ i, a i * (reading (r i) x y z)^2) =
      (s-t)^2*y^2 + 2 * reading s x y z * reading t x y z := by
    change a ⬝ᵥ (fun i => (reading (r i) x y z)^2) = _
    rw [← square_table,dotProduct_mulVec]
    unfold a
    rw [vecMul_vecMul,nonsing_inv_mul M hM,vecMul_one,cross_identity]
  simp only [mul_assoc ((s-t)^2)⁻¹,← mul_sum,he]
  have hn : (s-t)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hst)
  calc
    y^2 = ((s-t)^2)⁻¹ * ((s-t)^2*y^2) := (inv_mul_cancel_left₀ hn _).symm
    _ = _ := by ring

end PhasePrices.Line
