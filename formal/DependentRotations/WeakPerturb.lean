import DependentRotations.WeakGauge

/-!
# Perturbing both entries of a small commutator
-/

noncomputable section
namespace DependentRotations.Mixing.BracketDistance
open scoped commutatorElement

variable {K : Type*} [Group K] {d : K → K → ℝ} (hd : BracketDistance d)
include hd

theorem mul_le (x x' y y' : K) :
    d (x*y) (x'*y') ≤ d x x' + d y y' := by
  simpa only [hd.left,hd.right] using hd.triangle (x*y) (x'*y) (x'*y')

theorem inv_eq (x y : K) : d x⁻¹ y⁻¹ = d x y := by
  rw [← hd.left x x⁻¹ y⁻¹, mul_inv_cancel, ← hd.right y 1 (x*y⁻¹),
    one_mul, inv_mul_cancel_right, hd.symm]

theorem perturb_left (x x' y : K) :
    d ⁅x,y⁆ ⁅x',y⁆ ≤ 2 * d x x' * d y 1 := by
  have he : x'⁻¹ * ⁅x,y⁆ * (y*x'*y⁻¹) = ⁅x'⁻¹*x,y⁆ := by
    simp only [commutatorElement_def]
    group
  have hf : x'⁻¹ * ⁅x',y⁆ * (y*x'*y⁻¹) = 1 := by
    rw [commutatorElement_def]
    group
  rw [← hd.left x'⁻¹ ⁅x,y⁆ ⁅x',y⁆, ← hd.right (y*x'*y⁻¹) (x'⁻¹ * ⁅x,y⁆) (x'⁻¹ * ⁅x',y⁆),
    he, hf, ← hd.left x'⁻¹ x x', inv_mul_cancel]
  exact hd.quadratic _ _

theorem perturb_right (x y y' : K) :
    d ⁅x,y⁆ ⁅x,y'⁆ ≤ 2 * d y y' * d x 1 := by
  have he (z : K) : ⁅x,z⁆⁻¹ = ⁅z,x⁆ := by
    simp only [commutatorElement_def]
    group
  rw [← hd.inv_eq ⁅x,y⁆ ⁅x,y'⁆, he, he]
  exact hd.perturb_left _ _ _

theorem perturb {x x' y y' : K} {δ A : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hx : d x 1 ≤ A * Real.sqrt δ) (hy : d y 1 ≤ A * Real.sqrt δ)
    (hx' : d x' x ≤ δ) (hy' : d y' y ≤ δ) :
    d ⁅x',y'⁆ ⁅x,y⁆ ≤ (4*A+2)*δ*Real.sqrt δ := by
  have hs : δ ≤ Real.sqrt δ := by
    nlinarith [Real.sq_sqrt hδ.le, Real.sqrt_nonneg δ]
  have hys : d y' 1 ≤ (A+1)*Real.sqrt δ :=
    (hd.triangle y' y 1).trans ((add_le_add (hy'.trans hs) hy).trans (le_of_eq (by ring)))
  refine (hd.triangle _ ⁅x,y'⁆ _).trans ?_
  calc
    _ ≤ 2 * d x' x * d y' 1 + 2 * d y' y * d x 1 :=
      add_le_add (hd.perturb_left _ _ _) (hd.perturb_right _ _ _)
    _ ≤ 2 * δ * ((A+1)*Real.sqrt δ) + 2 * δ * (A*Real.sqrt δ) :=
      add_le_add (mul_le_mul (by linarith) hys (hd.nonneg _ _) (by positivity))
        (mul_le_mul (by linarith) hx (hd.nonneg _ _) (by positivity))
    _ = _ := by ring

end DependentRotations.Mixing.BracketDistance
