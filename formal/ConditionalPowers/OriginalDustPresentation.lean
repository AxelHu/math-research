import ConditionalPowers.OriginalDustSharp
import ConditionalPowers.OriginalDustPlanarLaw
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Real Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustPresentation
open OriginalDustWords OriginalDustPlanar OriginalDustSource FibreMeasure
/-- A dense G-delta of slopes in (1,2) yields a compact length-zero projection of one and the same explicit strongly separated four-corner system and its original equal-weight law. Every support point has full local dimension, not merely almost every point. -/
theorem fourCorners:
    IsCompact D ∧ IsProbabilityMeasure μ ∧ (∀ a b:Pair,a≠b → Disjoint (step a '' D) (step b '' D)) ∧
    D=⋃ a:Pair,step a '' D ∧ μ=∑ w:Word 1,(4:ℝ≥0∞)⁻¹ • μ.map (step (w 0)) ∧
    ∃ R:Set ℝ,IsGδ R ∧ Dense R ∧ ∀ t∈Ioo (1:ℝ) 2,t∈R →
     IsCompact (proj t '' D) ∧ volume (proj t '' D)=0 ∧ dimH (proj t '' D)=1 ∧
     ¬μ.map (proj t)≪volume ∧
     (∀ y∈proj t '' D,Tendsto (localSlope (μ.map (proj t)) y) (𝓝[>] 0) (𝓝 1)) ∧ exactLocal (μ.map (proj t)) 1:=by
  have cp:IsCompact D:=isCompact_range continuousP
  have pr:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map continuousP.measurable.aemeasurable
  refine ⟨cp,pr,(fun _ _ h=>separate h),split,OriginalDustPlanarLaw.original,OriginalDustBaire.R,?_,OriginalDustBaire.residualDense,?_⟩
  · exact IsGδ.iInter_of_isOpen (fun H=>(@isOpen_interior ℝ _ _).inter (OriginalDustBaire.bOpen H))
  · intro t ht good
    rw [←(project t).1,←(project t).2]
    obtain ⟨nul,every,ed⟩:=OriginalDustDimension.residual ht good
    have mass:law t (K t)=1:=by rw [←measure_univ (μ:=law t)];exact measure_congr (eventuallyEq_univ.mpr (carried t))
    have lower:1≤dimH (K t):=by simpa using mass_lower (law t) ed (s:=K t) (mass ▸ one_ne_zero)
    have upper:dimH (K t)≤1:=by
      apply (dimH_mono (subset_univ (K t))).trans_eq
      rw [Real.dimH_of_nonempty_interior (by simp)];simp
    exact ⟨compact t,nul,le_antisymm upper lower,(fun h=>one_ne_zero (mass.symm.trans (h nul))),every,ed⟩
#print axioms OriginalDustPlanarLaw.similarity
#print axioms fourCorners
#print axioms OriginalDustSharp.projection
#print axioms OriginalDustSharp.star
end ConditionalPowers.OriginalDustPresentation
