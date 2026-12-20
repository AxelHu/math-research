import DependentRotations.WeakComponent
import DependentRotations.WeakRare

/-!
# Canonical Haar probability on the closed derived subgroup

All structural instances attached to the derived subgroup are local.
The public comparison can therefore be stated using only the compact
group and its generators.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory TopologicalSpace

def compactHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem compactHaar_probability : IsProbabilityMeasure (compactHaar G) :=
  ⟨Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G))⟩

theorem compactHaar_invariant : (compactHaar G).IsHaarMeasure := by
  unfold compactHaar
  infer_instance

attribute [local instance] closedDerived_normal closedDerived_compact
  compactHaar_probability compactHaar_invariant

theorem compactHaar_unique (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    compactHaar G = μ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

theorem closedDerived_abelian [LocallyConnectedSpace K] :
    ∃ J : Subgroup (K ⧸ closedDerived K), J.FiniteIndex ∧ IsMulCommutative J :=
  virtually_abelian_quotient _ (componentDerived K).le_topologicalClosure

variable {α E : Type*} [DecidableEq α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] in
theorem trivial_kernel_nets (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K) [Subsingleton H]
    (v : α → K) (b : ℕ) :
    EqualCountNets H.subtype (fun g h : H => rotationDist ρ g h) v b := by
  intro B _
  refine ⟨0,0,Filter.Eventually.of_forall fun m => ⟨0,by simp,?_⟩⟩
  intro g
  refine ⟨1,[],?_,le_rfl,by simp,?_⟩
  · simp only [Subsingleton.elim g 1, rotationDist, sub_self, norm_zero]
    positivity
  · exact (map_one H.subtype).symm

end DependentRotations.Mixing
