module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Dimension identities for the two-end estimate

The restricted image of a linear map is measured by its kernel in
the ambient space. This is useful when a subspace has no preferred
coordinates, as for the space W of tangent directions in Section 8.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

variable {U : Type*} [AddCommGroup U] [Module K U]

theorem dim_map_inj {f : V →ₗ[K] U} (hf : Function.Injective f) (P : Submodule K V) :
    finrank K (P.map f) = finrank K P := by
  have e := LinearMap.finrank_range_of_inj
    (f := f.comp P.subtype) (hf.comp P.injective_subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at e
  exact e

variable [FiniteDimensional K V]

theorem dim_restrict (f : V →ₗ[K] U) (P : Submodule K V) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K V) =
      finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearMap.ker_comp, Submodule.range_subtype,
    ← dim_map_inj P.injective_subtype (f.ker.comap P.subtype),
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem dim_sup_ker (f : V →ₗ[K] U) (P : Submodule K V) :
    finrank K (P.map f) + finrank K (LinearMap.ker f) =
      finrank K (P ⊔ LinearMap.ker f : Submodule K V) := by
  have h := dim_restrict f P
  have g := Submodule.finrank_sup_add_finrank_inf_eq P f.ker
  omega

theorem dim_product [FiniteDimensional K U] (P : Submodule K V) (Q : Submodule K U) :
    finrank K (P.prod Q) = finrank K P + finrank K Q := by
  rw [(P.prodEquiv Q).finrank_eq, Module.finrank_prod]

end
end CommutingLifts.SmoothLocus
