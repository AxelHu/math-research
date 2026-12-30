module

public import CommutingLifts.SmoothLocusLast

/-!
# The two-end bound for commuting triples

Proposition 8.1 of the smoothness paper. Neither nilpotence nor a
hypothesis on the characteristic is needed in the linear argument.
The end motions are computed in the cokernel and kernel themselves;
the left side of the bound uses the actual quotient of the tangent
space T by the sum of W and XT.

The geometric comparison with dimensions of families and the earlier
volume-form argument are separate from the linear estimate here.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

local notation "Trip" => (E × E × E)

variable (X Y Z : Module.End K V)

variable (W₀ : Submodule K (Module.End K V × Module.End K V))

variable [FiniteDimensional K V]

theorem image_bound (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    finrank K (restrictedImage X Y Z W₀) + 2 * finrank K (Null X) ^ 2 ≤
      3 * finrank K E + finrank K (endMotions X Y Z W₀) := by
  have hfirst := dim_restrict
    ((LinearMap.fst K E (E × E)).comp (LinearMap.fst K Trip Trip))
    (restrictedImage X Y Z W₀)
  have hc := Submodule.finrank_mono (first_zero_corner X Y Z W₀)
  have hc' := dim_corner_kernel X
  have hmid := dim_restrict (linkedPairs K V) (firstCut X Y Z W₀)
  have hr := record_dimension X Y Z W₀ hxy hxz hW
  have hk := (Submodule.finrank_mono (last_kernel X Y Z W₀ hxy hxz hyz hW)).trans
    (Submodule.finrank_map_le _ _)
  have hd := dim_transfer_kernel X
  have ht := (transfer X).finrank_range_add_finrank_ker
  unfold records at hr
  unfold firstCut at hr hmid hk
  omega

/-- The subspace W + XT, viewed inside the tangent space T. -/
def insideTangent : Submodule K (tangent X Y Z) :=
  (accounted X Y Z W₀).comap (tangent X Y Z).subtype

omit [FiniteDimensional K V] in
theorem inside_dimension (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    finrank K (insideTangent X Y Z W₀) = finrank K (accounted X Y Z W₀) := by
  rw [← dim_map_inj (tangent X Y Z).injective_subtype, insideTangent,
    Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr (accounted_le X Y Z W₀ hxy hxz hyz hW)]

/-- The estimate in additive form, including the case dim B > 2s². -/
theorem two_end_cut (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    2 * finrank K (Null X) ^ 2 ≤
      finrank K ((tangent X Y Z) ⧸ insideTangent X Y Z W₀) +
      finrank K (endMotions X Y Z W₀) := by
  have hq := (insideTangent X Y Z W₀).finrank_quotient_add_finrank
  rw [inside_dimension X Y Z W₀ hxy hxz hyz hW] at hq
  have hi := image_dimension X Y Z W₀
  have hb := image_bound X Y Z W₀ hxy hxz hyz hW
  omega

end
end CommutingLifts.SmoothLocus
