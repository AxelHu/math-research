import PeakFlat.FixedComponentReduction
import PeakFlat.ProjectedClockPairs
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Restrict actual ambient operators continuously to the fixed space,
and realize the abstract reduced pair group with those operators. -/
noncomputable section
namespace PeakFlat.RestrictedSimilarityRepresentation
open Filter Set Topology PeakFlat.PeakProjectionSystem PeakFlat.FixedComponentReduction
open PeakFlat.ProjectedClockPairs

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem continuous_restrictLinear (W : Submodule ℝ V) :
    Continuous (restrictLinear W) := by
  unfold restrictLinear
  exact (continuous_const.clm_comp continuous_id).clm_comp continuous_const

def restrictRepresentation (W : Submodule ℝ V) (A : G →* (V →L[ℝ] V))
    (hA : ∀ g x,A g (W.starProjection x)=W.starProjection (A g x)) :
    G →* (W →L[ℝ] W) where
  toFun := fun g=>restrictLinear W (A g)
  map_one' := by
    ext x
    rw [restrictLinear_coe W (A 1) (hA 1),map_one]
    rfl
  map_mul' := by
    intro g h
    ext x
    change (restrictLinear W (A (g*h)) x : V)=
      (restrictLinear W (A g) (restrictLinear W (A h) x) : V)
    rw [restrictLinear_coe W (A (g*h)) (hA (g*h)),
      restrictLinear_coe W (A g) (hA g),restrictLinear_coe W (A h) (hA h),map_mul]
    rfl

def fixedSimilarityRepresentation (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (A : G →* (V →L[ℝ] V)) (r : G → ℝ)
    (hA : ∀ g,A g=r g • (U g).toContinuousLinearEquiv.toContinuousLinearMap) :
    G →* (fixedSpace U N →L[ℝ] fixedSpace U N) :=
  restrictRepresentation (fixedSpace U N) A
    (fun g x=>by rw [hA g]; exact fixedSpace_scaled_commutes U N g (r g) x)

theorem fixedSimilarityRepresentation_kills_normal
    (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (A : G →* (V →L[ℝ] V)) (r : G → ℝ)
    (hA : ∀ g,A g=r g • (U g).toContinuousLinearEquiv.toContinuousLinearMap)
    (hScale : ∀ g∈N,r g=1) (g : G) (hg : g∈N) :
    fixedSimilarityRepresentation U N A r hA g=1 := by
  ext x
  change (restrictLinear (fixedSpace U N) (A g) x : V)=x
  have HC : ∀ x,A g ((fixedSpace U N).starProjection x)=(fixedSpace U N).starProjection (A g x) := by
    rw [hA g]; exact fixedSpace_scaled_commutes U N g (r g)
  rw [restrictLinear_coe _ _ HC,hA g,hScale g hg,one_smul]
  exact x.2 g hg

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem actual_fixed_pairs_finite_kernel
    (U : G →* (V ≃ₗᵢ[ℝ] V)) (A : G →* (V →L[ℝ] V)) (r : G → ℝ)
    (hA : ∀ g,A g=r g • (U g).toContinuousLinearEquiv.toContinuousLinearMap)
    (hC : Continuous A) (hScale : ∀ g∈connectedComponent (1:G),r g=1)
    (c : G →* Multiplicative ℤ) [CompactSpace c.ker] :
    let W := fixedSpace U (Subgroup.connectedComponentOfOne G)
    Finite (clock (B:=W →L[ℝ] W) c (fixedSimilarityRepresentation U (Subgroup.connectedComponentOfOne G) A r hA)).ker := by
  dsimp only
  let N := Subgroup.connectedComponentOfOne G
  let W := fixedSpace U N
  letI : NormedRing (W →L[ℝ] W) := ContinuousLinearMap.toNormedRing
  letI : NormedAlgebra ℝ (W →L[ℝ] W) := ContinuousLinearMap.toNormedAlgebra
  let ρ := fixedSimilarityRepresentation U N A r hA
  have hρ : Continuous ρ := (continuous_restrictLinear (fixedSpace U N)).comp hC
  have hP (x : G) (hx : x∈connectedComponent (1:G)) : ρ x=1 :=
    fixedSimilarityRepresentation_kills_normal U N A r hA hScale x hx
  exact reduced_pair_clock_finite c ρ hρ hP

#print axioms actual_fixed_pairs_finite_kernel
end PeakFlat.RestrictedSimilarityRepresentation
