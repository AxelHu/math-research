import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Matrix directions in the sharpness examples. A parameter is a
linear map of the extra coordinates into the output space. -/

open Module
namespace SmoothDissonance.Parameters

variable {K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup D] [Module K D]

/-- Read one scalar component of a matrix on a specified input plane. -/
def observe (U : Submodule K V) (e : D →ₗ[K] K) :
    (V →ₗ[K] D) →ₗ[K] (U →ₗ[K] K) where
  toFun S := e.comp (S.comp U.subtype)
  map_add' S T := by ext; simp
  map_smul' c S := by ext; simp

theorem surjective (U : Submodule K V) (e : D →ₗ[K] K) (he : Function.Surjective e) :
    Function.Surjective (observe U e) := by
  intro f
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f
  obtain ⟨x,hx⟩ := he 1
  refine ⟨g.smulRight x, ?_⟩
  rw [← hg]
  ext u
  simp [observe, hx]

theorem vanishes (U : Submodule K V) (e : D →ₗ[K] K) (S : V →ₗ[K] D) :
    S ∈ LinearMap.ker (observe U e) ↔ ∀ x ∈ U, e (S x) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h (⟨x,hx⟩ : U)
  · intro h
    ext x
    exact h x x.property

/-- Codimension in the entire matrix space. With U equal to the whole
space this also gives the fibre dimension in the small-ball estimate. -/
theorem dimension [FiniteDimensional K V] [FiniteDimensional K D]
    (U : Submodule K V) (e : D →ₗ[K] K) (he : Function.Surjective e) :
    finrank K U + finrank K (LinearMap.ker (observe U e)) =
      finrank K V * finrank K D := by
  have h := (observe U e).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective U e he), finrank_top,
    finrank_linearMap_self, finrank_linearMap] at h
  exact h

end SmoothDissonance.Parameters
