import CutOverlaps.QuotientNeighbourhood
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The geometric input is stated on honest invariant real
subspaces. The map to the quotient is orthogonal projection
onto the complement in the original Euclidean space. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Submodule
variable {A K : Type*} [Fintype K] {s : A → RatioMark K}

abbrev Plane (K : Type*) [Fintype K] := Submodule ℝ (Space K)
abbrev Rotation (K : Type*) [Fintype K] := Space K ≃ₗᵢ[ℝ] Space K

def invariant (s : A → RatioMark K) (V : Plane K) :=
  ∀ a x, x ∈ V → (s a).unitaryPart x ∈ V

def perpendicular (V : Plane K) : Endo K := Vᗮ.starProjection

theorem projection_size (V : Plane K) : ‖perpendicular V‖ ≤ 1 :=
  starProjection_norm_le _

theorem split_plane (V : Plane K) (x : Space K) :
    perpendicular V x + V.starProjection x = x := by
  rw [perpendicular,starProjection_orthogonal_val,sub_add_cancel]

theorem kills (V : Plane K) {x : Space K} (hx : x ∈ V) : perpendicular V x = 0 := by
  rw [perpendicular,starProjection_orthogonal_val,starProjection_eq_self_iff.mpr hx,sub_self]

theorem reverse_inclusion (V : Plane K) (U : Rotation K)
    (fwd : ∀ x ∈ V, U x ∈ V) : ∀ x ∈ V, U.symm x ∈ V := by
  let f : V →ₗ[ℝ] V :=
    (U.toLinearEquiv.toLinearMap.comp V.subtype).codRestrict V (fun x => fwd _ x.property)
  have inj : Function.Injective f := fun _ _ e => Subtype.ext
    (U.injective (congrArg Subtype.val e))
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨x,hx⟩
  have e : U y.val = x := congrArg Subtype.val hy
  rw [←e,U.symm_apply_apply]
  exact y.property

theorem rotate_plane (V : Plane K) (U : Rotation K)
    (fwd : ∀ x ∈ V, U x ∈ V) (x : Space K) :
    perpendicular V (U x) = U (perpendicular V x) := by
  have e : V.starProjection (U x) = U (V.starProjection x) := by
    apply eq_starProjection_of_mem_of_inner_eq_zero (fwd _ (V.starProjection_apply_mem _))
    intro w hw
    have h := reverse_inclusion V U fwd w hw
    rw [←map_sub,←U.apply_symm_apply w,U.inner_map_map]
    exact starProjection_inner_eq_zero x _ h
  rw [perpendicular,starProjection_orthogonal_val,starProjection_orthogonal_val,e,map_sub]

theorem invariant.respects {V : Plane K} (h : invariant s V) :
    respects s (perpendicular V) := by
  intro a x
  rw [RatioMark.act_unitary,map_smul,rotate_plane _ _ (h a),norm_smul,
    Real.norm_of_nonneg (s a).pos.le,LinearIsometryEquiv.norm_map]

end CutOverlaps.Dictionary.Past.Quotient
