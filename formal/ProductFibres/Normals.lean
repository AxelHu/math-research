import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Sphere normals for a strictly convex norm and the sharpness patch.
These arguments use no Euclidean inner product, except for the explicit
stereographic identity at the end.
-/
open Filter
open scoped Topology

namespace ProductFibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A supporting functional distinguishes points of each strictly
convex sphere, not just an open dense subset of that sphere. -/
theorem support_injective [StrictConvexSpace ℝ E]
    {x y : E} {φ : E →L[ℝ] ℝ} (hφ : ∀ z, φ z ≤ ‖z‖)
    (hx : φ x = ‖x‖) (hy : φ y = ‖y‖) (hs : ‖x‖ = ‖y‖) : x = y := by
  have hxy := hφ (x + y)
  rw [map_add, hx, hy] at hxy
  exact (sameRay_iff_norm_add.mpr ((norm_add_le x y).antisymm hxy)).eq_of_norm_eq hs

/-- The only norming functional at a smooth point is the derivative. -/
theorem support_unique {x : E} {φ J : E →L[ℝ] ℝ}
    (hJ : HasFDerivAt (fun z : E => ‖z‖) J x)
    (hφ : ∀ z, φ z ≤ ‖z‖) (hx : φ x = ‖x‖) : J = φ := by
  have h : IsLocalMin ((fun z : E => ‖z‖) - ⇑φ) x := by
    apply Eventually.of_forall
    intro y
    change ‖x‖ - φ x ≤ ‖y‖ - φ y
    rw [hx, sub_self]
    exact sub_nonneg.mpr (hφ y)
  exact sub_eq_zero.mp (h.hasFDerivAt_eq_zero (hJ.sub φ.hasFDerivAt))

/-- The midpoint of two distinct points on the dual sphere cannot
attain the primal norm at a smooth point. This excludes even a short
relatively open segment in the affine hull used for the pin equations. -/
theorem dual_no_segment {x : E} {φ ψ J : E →L[ℝ] ℝ}
    (hJ : HasFDerivAt (fun z : E => ‖z‖) J x)
    (hφ : ∀ z, φ z ≤ ‖z‖) (hψ : ∀ z, ψ z ≤ ‖z‖)
    (hx : (φ x + ψ x) / 2 = ‖x‖) : φ = ψ := by
  exact (support_unique hJ hφ (by linarith [hφ x, hψ x])).symm.trans
    (support_unique hJ hψ (by linarith [hφ x, hψ x]))

/-- The two parts of the patch at squared parameter length t give
a point of the sphere of radius a. Orthogonal pins see only a. -/
theorem radial_patch (a t c : ℝ) (ht : 0 ≤ t) :
    ((2 * a / (1 + t)) ^ 2 * t + (a * (1 - t) / (1 + t)) ^ 2) + c = a ^ 2 + c := by
  have h : 1 + t ≠ 0 := by linarith
  field_simp
  ring

/-- Explicit inverse on the positive radial interval, after recovering
the radius from the previous identity. -/
theorem radial_patch_inv (a t x : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    (2 * a * x / (1 + t)) / (a + a * (1 - t) / (1 + t)) = x := by
  have h : 1 + t ≠ 0 := by linarith
  have he : a + a * (1 - t) / (1 + t) = 2 * a / (1 + t) := by
    field_simp
    ring
  rw [he]
  field_simp

end ProductFibres
