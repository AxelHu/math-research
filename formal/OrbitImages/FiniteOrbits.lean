import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Separation.Connected
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The finite-orbit criterion from Section 1. The Lie-theoretic
finite-index fact is an explicit input. The continuous-action argument
does not require a particular coordinate model of the Grassmannian. -/

noncomputable section
open Set

namespace OrbitImages.FiniteOrbits

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]

/-- The connected component of the identity fixes every element with
finite orbit. -/
theorem component_fixes_of_finite (x : X) (hfin : (MulAction.orbit G x).Finite) :
    Subgroup.connectedComponentOfOne G ≤ MulAction.stabilizer G x := by
  intro g hg
  apply MulAction.mem_stabilizer_iff.mpr
  let U := (fun k : G => k • x) '' connectedComponent (1:G)
  have hpre : IsPreconnected U :=
    isPreconnected_connectedComponent.image _ (continuous_id.smul continuous_const).continuousOn
  have incl : U⊆MulAction.orbit G x := by
    rintro _ ⟨k,_,rfl⟩
    exact MulAction.mem_orbit_iff.mpr ⟨k,rfl⟩
  have finiteU := hfin.subset incl
  have subs : U.Subsingleton := by
    by_contra! ne
    exact (hpre.infinite_of_nontrivial ne) finiteU
  have h₁ : g•x∈U := ⟨g,hg,rfl⟩
  have h₂ : x∈U := ⟨1,mem_connectedComponent,one_smul G x⟩
  exact subs h₁ h₂

/-- With the finite-index hypothesis satisfied by compact Lie groups,
invariance under the identity component is also sufficient. -/
theorem finite_orbit_iff_component_fixes [Subgroup.FiniteIndex (Subgroup.connectedComponentOfOne G)]
    (x : X) :
    (MulAction.orbit G x).Finite ↔
      Subgroup.connectedComponentOfOne G ≤ MulAction.stabilizer G x := by
  constructor
  · exact component_fixes_of_finite x
  · intro h
    letI : (MulAction.stabilizer G x).FiniteIndex := Subgroup.finiteIndex_of_le h
    letI : Finite (MulAction.orbit G x) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G x).symm
    exact Set.toFinite _

/-- A compact locally connected group (as in the compact Lie setting of
the paper) satisfies the criterion directly, without assuming an
index bound or choosing representatives. -/
theorem finite_orbit_iff_component_fixes_compact [CompactSpace G] [LocallyConnectedSpace G]
    (x : X) :
    (MulAction.orbit G x).Finite ↔
      Subgroup.connectedComponentOfOne G ≤ MulAction.stabilizer G x := by
  constructor
  · exact component_fixes_of_finite x
  · intro h
    have lc : IsLocallyConstant (fun k : G => k • x) := by
      apply IsLocallyConstant.of_constant_on_connected_components
      intro g k hk
      let shift (u : G) := g⁻¹*u
      have hc : Continuous shift := continuous_const.mul continuous_id
      have a := hc.image_connectedComponent_subset g (mem_image_of_mem shift hk)
      change g⁻¹*k ∈ connectedComponent (g⁻¹*g) at a
      rw [inv_mul_cancel] at a
      have b : (g⁻¹*k)•x=x := MulAction.mem_stabilizer_iff.mp (h a)
      have e := congrArg (g • ·) b
      change g • ((g⁻¹*k)•x) = g•x at e
      rwa [←mul_smul,←mul_assoc,mul_inv_cancel,one_mul] at e
    exact lc.range_finite

end OrbitImages.FiniteOrbits
