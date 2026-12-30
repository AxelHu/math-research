module
public import CommutingLifts.CutWallsCross
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Finset.Max

/-!
# Simultaneous direct sum decomposition detected by leading coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Adapted
open Module LinearMap

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ι : Type*} (L : Finset ι → Submodule K X)

def assemble (T : Finset ι) :
    ((i : T.powerset) → L i) →ₗ[K] X where
  toFun := fun v => ∑ i, (v i : X)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

/-- The ambient spaces for the different split quotients may be put into
one common space, for instance their direct sum. -/
structure Detection (W : Type*) [AddCommGroup W] [Module K W] where
  D : Finset ι → (X →ₗ[K] W)
  detect : ∀ S x, x ∈ L S → D S x = 0 → x = 0
  off : ∀ S T, ¬ S ⊆ T → ∀ x, x ∈ L T → D S x = 0

variable {L} {W : Type*} [AddCommGroup W] [Module K W] (e : Detection L W)

include e in
theorem independence (T : Finset ι) : Function.Injective (assemble L T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hh : (univ.filter (fun i : T.powerset => v i ≠ 0)).Nonempty := by
    by_contra he
    apply hn
    funext i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image _ (fun i : T.powerset => i.val.card) hh
  have val := congrArg (e.D s.val) hv
  change e.D s.val (∑ i, (v i : X)) = e.D s.val 0 at val
  rw [map_sum, map_zero, sum_eq_single_of_mem s (mem_univ _)] at val
  · exact (mem_filter.mp hs).2 (Subtype.ext (e.detect _ _ (v s).property val))
  intro t _ hts
  by_cases ht : v t = 0
  · simp [ht]
  refine e.off _ _ ?_ _ (v t).property
  intro hst
  exact hts (Subtype.ext (eq_of_subset_of_card_le hst
    (hm t (mem_filter.mpr ⟨mem_univ _, ht⟩))).symm)

include e in
theorem common [FiniteDimensional K X] (T : Finset ι) (Q : Submodule K X)
    (incl : ∀ S ⊆ T, L S ≤ Q)
    (dim : finrank K Q = ∑ S ∈ T.powerset, finrank K (L S)) :
    (assemble L T).range = Q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact Q.sum_mem fun i _ => incl i.val (mem_powerset.mp i.property) (v i).property
  · rw [LinearMap.finrank_range_of_inj (independence e T), finrank_pi_fintype, dim]
    exact sum_attach _ (fun S => finrank K (L S))

end Adapted

end CutWalls

end
end CommutingLifts
