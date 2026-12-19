import PeakFlat.FiniteCompactOperatorImage
import PeakFlat.DiscreteRotationGeneration

/-! A projected clock-zero fiber is the image of the original compact
rotation kernel. Faithfulness on this zero fiber then gives the finite
kernel needed for the renewal chain. -/
noncomputable section
namespace PeakFlat.FiniteProjectedClockKernel
open Function Set Topology PeakFlat.FiniteCompactOperatorImage PeakFlat.DiscreteRotationGeneration
variable {G G' B : Type*} [Group G] [Group G'] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedRing B] [NormedAlgebra ℝ B]

theorem finite_projected_kernel
    (F : G →* G') (hF : Function.Surjective F) (c : G' →* Multiplicative ℤ)
    (ρ : G' →* B) (hρ : Continuous (ρ.comp F))
    [CompactSpace ((c.comp F).ker)]
    (hC : ∀ x∈connectedComponent (1:G),ρ (F x)=1)
    (hFaithful : ∀ x y : c.ker,ρ x=ρ y → x=y) :
    Finite c.ker := by
  let K := (c.comp F).ker
  let F₀ : K →* B := (ρ.comp F).comp K.subtype
  have hF₀ : Continuous F₀ := hρ.comp continuous_subtype_val
  have hKill (x : K) (hx : x∈connectedComponent (1:K)) : F₀ x=1 := by
    have H := (continuous_subtype_val : Continuous (Subtype.val : K→G)).image_connectedComponent_subset (1:K)
    apply hC
    exact H (mem_image_of_mem _ hx)
  let S := Set.range F₀
  have hFin : S.Finite := compact_hom_range_finite_of_kills_component F₀ hF₀ hKill
  letI : Finite S := hFin
  have hm (x : c.ker) : ρ x ∈ S := by
    obtain ⟨g,hg⟩ := hF x
    have hK : g∈K := by change c (F g)=1; exact hg.symm ▸ x.2
    exact ⟨⟨g,hK⟩,congrArg ρ hg⟩
  exact Finite.of_injective (fun x : c.ker => (⟨ρ x,hm x⟩ : S))
    (fun x y h=>hFaithful x y (congrArg Subtype.val h))

theorem projected_group_is_discrete
    [TopologicalSpace G'] [T1Space G'] [IsTopologicalGroup G']
    [TopologicalSpace (Multiplicative ℤ)] [DiscreteTopology (Multiplicative ℤ)]
    (F : G →* G') (hF : Function.Surjective F) (c : G' →* Multiplicative ℤ) (hc : Continuous c)
    (ρ : G' →* B) (hρ : Continuous (ρ.comp F))
    [CompactSpace ((c.comp F).ker)]
    (hC : ∀ x∈connectedComponent (1:G),ρ (F x)=1)
    (hFaithful : ∀ x y : c.ker,ρ x=ρ y → x=y) :
    DiscreteTopology G' := by
  letI : Finite c.ker := finite_projected_kernel F hF c ρ hρ hC hFaithful
  exact discrete_of_finite_clock_fiber c hc (show (c ⁻¹' {1}).Finite from ‹Finite c.ker›)

#print axioms finite_projected_kernel
#print axioms projected_group_is_discrete
end PeakFlat.FiniteProjectedClockKernel
