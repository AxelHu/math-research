import PeakFlat.FixedComponentReduction
import Mathlib.Topology.Algebra.Group.Quotient

/-! Once the identity component of the compact rotation group is open
(as for a compact Lie group), its quotient is finite. Its action on the
fixed subspace is therefore represented by a finite group. -/
noncomputable section
namespace PeakFlat.IdentityComponentQuotient
open Function Set Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance identityComponentNormal : (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem n hn g := by
    have hc : Continuous (fun x : G=>g*x*g⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
    have H := hc.image_connectedComponent_subset (1:G)
    have hn' : n∈connectedComponent (1:G) := hn
    have h := H (mem_image_of_mem _ hn')
    change g*n*g⁻¹ ∈ connectedComponent (1:G)
    simpa only [mul_one,mul_inv_cancel] using h

theorem finite_quotient_of_compact_open (N : Subgroup G) [N.Normal] [CompactSpace G]
    (hN : IsOpen (N : Set G)) : Finite (G ⧸ N) := by
  letI : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN
  exact finite_of_compact_of_discrete

theorem finite_identity_component_quotient [CompactSpace G]
    (hN : IsOpen ((Subgroup.connectedComponentOfOne G : Subgroup G) : Set G)) :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) :=
  finite_quotient_of_compact_open _ hN

open FixedComponentReduction
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def fixedRestriction (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (g : G) : fixedSpace U N ≃ₗᵢ[ℝ] fixedSpace U N where
  toLinearEquiv :=
    { toFun := fun x=>⟨U g x,fixedSpace_invariant U N g x x.2⟩
      invFun := fun x=>⟨U g⁻¹ x,fixedSpace_invariant U N g⁻¹ x x.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change U g⁻¹ (U g x) = x
        rw [←show U (g⁻¹*g) (x : V)=U g⁻¹ (U g x) by rw [map_mul]; rfl,inv_mul_cancel,map_one]
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        change U g (U g⁻¹ x) = x
        rw [←show U (g*g⁻¹) (x : V)=U g (U g⁻¹ x) by rw [map_mul]; rfl,mul_inv_cancel,map_one]
        rfl
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (U g) (x : V) (y : V)
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact map_smul (U g) r (x : V) }
  norm_map' := fun x=>(U g).norm_map x

def fixedRestrictionHom (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal] :
    G →* (fixedSpace U N ≃ₗᵢ[ℝ] fixedSpace U N) where
  toFun := fixedRestriction U N
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change U 1 x=x
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change U (g*h) x=U g (U h x)
    rw [map_mul]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fixedRestriction_trivial (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (g : G) (hg : g∈N) : fixedRestrictionHom U N g=1 := by
  apply LinearIsometryEquiv.ext
  intro x
  apply Subtype.ext
  exact x.2 g hg

def fixedRotationQuotient (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal] :
    G ⧸ N →* (fixedSpace U N ≃ₗᵢ[ℝ] fixedSpace U N) :=
  QuotientGroup.lift N (fixedRestrictionHom U N) (fun g hg=>fixedRestriction_trivial U N g hg)

theorem finite_fixed_rotation_range [CompactSpace G] (U : G →* (V ≃ₗᵢ[ℝ] V))
    (hN : IsOpen (Subgroup.connectedComponentOfOne G : Set G)) :
    (Set.range (fixedRestrictionHom U (Subgroup.connectedComponentOfOne G))).Finite := by
  let N := Subgroup.connectedComponentOfOne G
  letI : Finite (G ⧸ N) := finite_identity_component_quotient hN
  have H : (Set.range (fixedRotationQuotient U N)).Finite := Set.finite_range _
  apply H.subset
  rintro _ ⟨g,rfl⟩
  exact ⟨QuotientGroup.mk g,rfl⟩

#print axioms finite_fixed_rotation_range
#print axioms finite_identity_component_quotient
end PeakFlat.IdentityComponentQuotient
