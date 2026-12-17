import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The rank cost for changing quotient kernels. Neither is required to be
contained in the other. The global analytic rank is a maximum over
differentials, so the estimate applies simultaneously to that maximum.
-/

open Module Submodule

namespace ResonantClocks

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

theorem restricted_rank_nullity (T : E →ₗ[K] F) (V : Submodule K E) :
    finrank K (V.map T) + finrank K (V ⊓ T.ker : Submodule K E) = finrank K V := by
  have h := (T.comp V.subtype).finrank_range_add_finrank_ker
  have hincl : (V ⊓ T.ker : Submodule K E) ≤ V := inf_le_left
  have hker := (comapSubtypeEquivOfLe hincl).finrank_eq
  rw [comap_inf, comap_subtype_self, top_inf_eq] at hker
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, hker] at h

theorem rank_transfer (T : E →ₗ[K] F) (P : E →ₗ[K] G) (V : Submodule K E) :
    finrank K (V.map T) ≤ finrank K (P.ker.map T) + finrank K (V.map P) := by
  let W : Submodule K E := V ⊓ P.ker
  have hW : W ≤ V := inf_le_left
  have hT : W.map T ≤ P.ker.map T := map_mono inf_le_right
  have hI : (W ⊓ T.ker : Submodule K E) ≤ V ⊓ T.ker := inf_le_inf_right _ hW
  have hi := finrank_mono hI
  have ht := finrank_mono hT
  have hr := restricted_rank_nullity T V
  have hw := restricted_rank_nullity T W
  have hp : finrank K (V.map P) + finrank K W = finrank K V :=
    restricted_rank_nullity P V
  omega

/-- Combining a focused subspace with a geometric price test gives a
single admissible kernel working for every differential. -/
theorem rank_family {ι : Type*} (T : ι → E →ₗ[K] F) (P : E →ₗ[K] G)
    (V : Submodule K E) (l g : ℕ)
    (h : ∀ i, finrank K (P.ker.map (T i)) ≤ l)
    (hg : finrank K (V.map P) ≤ g) :
    ∀ i, finrank K (V.map (T i)) ≤ l + g :=
  fun i => (rank_transfer (T i) P V).trans (Nat.add_le_add (h i) hg)

end ResonantClocks
