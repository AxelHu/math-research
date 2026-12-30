module

public import CommutingLifts.SmoothLocusTransfer

/-!
# The two rectangular corners

The first component of the six-matrix calculation restricts to a
map from ker X into V / XV. At the last stage, the remaining first
component in the other triple factors in the opposite direction.
Both Hom spaces have dimension s² for s = dim ker X.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

variable (X : Module.End K V)

/-- Restriction to the kernel followed by projection onto the cokernel. -/
def corner : E →ₗ[K] (Null X →ₗ[K] Cok X) :=
  sandwich (project X) (embed X)

theorem corner_surjective : Function.Surjective (corner X) := by
  intro D
  refine ⟨(sectionQ X).comp (D.comp (retractN X)),?_⟩
  apply LinearMap.ext
  intro x
  change project X (sectionQ X (D (retractN X (embed X x)))) = D x
  rw [retractN_spec,sectionQ_spec]

/-- Endomorphisms with left and right product by X equal to zero. -/
def bridge : (Cok X →ₗ[K] Null X) →ₗ[K] E :=
  sandwich (embed X) (project X)

theorem bridge_injective : Function.Injective (bridge X) := by
  intro D D' he
  apply LinearMap.ext
  intro x
  apply (LinearMap.ker X).injective_subtype
  have h := LinearMap.congr_fun he (sectionQ X x)
  change embed X (D (project X (sectionQ X x))) =
    embed X (D' (project X (sectionQ X x))) at h
  rw [sectionQ_spec] at h
  exact h

theorem bridge_range :
    LinearMap.range (bridge X) = LinearMap.ker (transfer X) := by
  apply le_antisymm
  · rintro _ ⟨D,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      exact X_kernel X (D (project X x))
    · apply LinearMap.ext
      intro x
      change embed X (D (project X (X x))) = 0
      rw [quotient_X,map_zero,map_zero]
  · intro R hR
    have he : (X * R, R * X) = ((0 : E), (0 : E)) := LinearMap.mem_ker.mp hR
    obtain ⟨hL,hR'⟩ := Prod.mk.inj he
    refine ⟨(retractN X).comp (R.comp (sectionQ X)),?_⟩
    apply LinearMap.ext
    intro v
    have hv : sectionQ X (project X v) - v ∈ LinearMap.range X :=
      (quotient_zero X _).mp (by rw [map_sub,sectionQ_spec,sub_self])
    obtain ⟨u,hu⟩ := hv
    have hk : R v ∈ LinearMap.ker X := by
      rw [LinearMap.mem_ker,← mul_apply_eq_comp,hL,LinearMap.zero_apply]
    change embed X (retractN X (R (sectionQ X (project X v)))) = R v
    have hr : R (sectionQ X (project X v)) = R v := by
      rw [← sub_eq_zero,← map_sub,← hu,← mul_apply_eq_comp,hR',LinearMap.zero_apply]
    rw [hr]
    exact congrArg (embed X) (retractN_spec X ⟨R v,hk⟩)

variable [FiniteDimensional K V]

theorem end_dimensions : finrank K (Cok X) = finrank K (Null X) := by
  have h := X.finrank_range_add_finrank_ker
  have g := X.range.finrank_quotient_add_finrank
  change finrank K (V ⧸ LinearMap.range X) = finrank K (LinearMap.ker X)
  omega

theorem dim_transfer_kernel :
    finrank K (LinearMap.ker (transfer X)) = finrank K (Null X) ^ 2 := by
  rw [← bridge_range, LinearMap.finrank_range_of_inj (bridge_injective X),
    Module.finrank_linearMap, end_dimensions, pow_two]

theorem dim_corner_kernel :
    finrank K (Null X) ^ 2 + finrank K (LinearMap.ker (corner X)) = finrank K E := by
  have h := (corner X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (corner_surjective X), finrank_top,
    Module.finrank_linearMap, end_dimensions, ← pow_two] at h
  exact h

end
end CommutingLifts.SmoothLocus
