import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank of the bordered constraint operator

The constraint map need not be surjective. The multipliers in the kernel
are determined up to a functional on the cokernel of the constraint map.
Projecting the full kernel onto the restricted kernel accounts for exactly
these extra null directions. No choice of independent constraint rows or
assumption on the characteristic is needed.
-/

namespace PhaseScales

open LinearMap Module

variable {K E U : Type*} [Field K] [AddCommGroup E] [Module K E]
variable [AddCommGroup U] [Module K U]

/-- Restrict a bilinear form to both entries in the constraint kernel. -/
def restricted (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    ker M →ₗ[K] Dual K (ker M) :=
  (ker M).dualRestrict.comp (D.comp (ker M).subtype)

/-- The map represented in dual coordinates by the bordered matrix
with blocks D, transpose M, M, zero. -/
def border (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    E × Dual K U →ₗ[K] Dual K E × U :=
  ((D.comp (fst K E (Dual K U))) + M.dualMap.comp (snd K E (Dual K U))).prod
    (M.comp (fst K E (Dual K U)))

theorem border_apply (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) (x : E) (y : Dual K U) :
    border D M (x,y) = (D x + M.dualMap y, M x) := rfl

theorem mem_ker_border {D : E →ₗ[K] Dual K E} {M : E →ₗ[K] U} {z : E × Dual K U} :
    z ∈ ker (border D M) ↔ D z.1 + M.dualMap z.2 = 0 ∧ M z.1 = 0 :=
  Prod.ext_iff

/-- A constrained vector is radical precisely when its image has a
Lagrange multiplier, even with redundant constraints. -/
theorem mem_ker_restricted (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) (x : ker M) :
    x ∈ ker (restricted D M) ↔ D x.val ∈ range M.dualMap := by
  rw [range_dualMap_eq_dualAnnihilator_ker]
  rfl

/-- Project the full kernel to the kernel of the restricted form. -/
def projectKernel (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    ker (border D M) →ₗ[K] ker (restricted D M) where
  toFun z :=
    ⟨⟨z.val.1, (mem_ker_border.mp z.property).2⟩, by
      apply (mem_ker_restricted D M _).mpr
      refine ⟨-z.val.2, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (mem_ker_border.mp z.property).1).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projectKernel_surjective (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    Function.Surjective (projectKernel D M) := by
  intro x
  obtain ⟨y, hy⟩ := (mem_ker_restricted D M x.val).mp x.property
  refine ⟨⟨(x.val.val,-y), mem_ker_border.mpr ⟨?_, x.val.property⟩⟩, rfl⟩
  change D x.val.val + M.dualMap (-y) = 0
  rw [map_neg, hy, add_neg_cancel]

/-- The residual kernel of the projection consists of the unused
multiplier directions. -/
def residualEquiv (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    ker (projectKernel D M) ≃ₗ[K] ker M.dualMap where
  toFun z := ⟨z.val.val.2, by
    have hx : z.val.val.1 = 0 :=
      congrArg (fun v : ker (restricted D M) => v.val.val) (mem_ker.mp z.property)
    have h := (mem_ker_border.mp z.val.property).1
    rw [hx, map_zero, zero_add] at h
    exact h⟩
  invFun y := ⟨⟨(0,y.val), mem_ker_border.mpr
    ⟨by change D 0 + M.dualMap y.val = 0; rw [map_zero, mem_ker.mp y.property, zero_add],
      map_zero M⟩⟩, rfl⟩
  left_inv z := by
    have hx : z.val.val.1 = 0 :=
      congrArg (fun v : ker (restricted D M) => v.val.val) (mem_ker.mp z.property)
    exact Subtype.ext (Subtype.ext (Prod.ext hx.symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K E] [FiniteDimensional K U]

/-- Rank identity including the entire redundant constraint space. -/
theorem border_rank (D : E →ₗ[K] Dual K E) (M : E →ₗ[K] U) :
    finrank K (range (border D M)) =
      finrank K (range (restricted D M)) + 2 * finrank K (range M) := by
  have total := (border D M).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, Subspace.dual_finrank_eq] at total
  have con := M.finrank_range_add_finrank_ker
  have dual := M.dualMap.finrank_range_add_finrank_ker
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at dual
  have rest := (restricted D M).finrank_range_add_finrank_ker
  have proj := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := ↥(ker (border D M))) (V₂ := ↥(ker (restricted D M))) (projectKernel D M)
  rw [range_eq_top.mpr (projectKernel_surjective D M), finrank_top,
    (residualEquiv D M).finrank_eq] at proj
  omega

end PhaseScales
