import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The compression used in Section 4 is not required to be
injective. Its kernel may be much larger than the starting space. -/
open Module
namespace BinaryTransverse
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- A projected pivot count augments a rank bound in the kernel. -/
theorem compression (R S : Submodule K V) (π : V →ₗ[K] W)
    {b c : ℕ} (start : S ≤ R) (killed : S ≤ LinearMap.ker π)
    (hb : b ≤ finrank K S) (hc : c ≤ finrank K (R.map π)) :
    b + c ≤ finrank K R := by
  let J := S.comap R.subtype
  have hj : J.map R.subtype = S := by
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_subtype]
    exact start
  have eq := (J.equivMapOfInjective R.subtype R.subtype_injective).finrank_eq
  rw [hj] at eq
  have sub : J ≤ (π.domRestrict R).ker := by
    rw [LinearMap.ker_domRestrict]
    exact Submodule.comap_mono killed
  have hk := Submodule.finrank_mono sub
  have h := (π.domRestrict R).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  omega

/-- Two families supply the dimensions in the compression estimate.
Only the second family needs to stay independent after projection. -/
theorem compression_of_independent (R : Submodule K V) (π : V →ₗ[K] W)
    {b c : ℕ} (A : Fin b → V) (B : Fin c → V)
    (ha : ∀ i, A i ∈ R) (hb : ∀ j, B j ∈ R)
    (zero : ∀ i, π (A i) = 0)
    (ind : LinearIndependent K A) (proj : LinearIndependent K (π ∘ B)) :
    b + c ≤ finrank K R := by
  let S := Submodule.span K (Set.range A)
  have start : S ≤ R := Submodule.span_le.mpr (Set.range_subset_iff.mpr ha)
  have killed : S ≤ LinearMap.ker π :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => LinearMap.mem_ker.mpr (zero i))
  have image : Submodule.span K (Set.range (π ∘ B)) ≤ R.map π := by
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => ⟨B j,hb j,rfl⟩)
  apply compression R S π start killed
  · simpa [S] using (finrank_span_eq_card ind).ge
  · have h := Submodule.finrank_mono image
    rwa [finrank_span_eq_card proj, Fintype.card_fin] at h

end BinaryTransverse
