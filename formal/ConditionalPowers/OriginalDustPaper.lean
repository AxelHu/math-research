import ConditionalPowers.OriginalDustPresentation
import ConditionalPowers.OriginalDustEuclidean
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Real Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustPaper
open OriginalDustWords OriginalDustEuclidean FibreMeasure
/-- The endpoint example as a strongly separated system in the actual Euclidean plane, with a fixed natural invariant probability and genuine continuous real-linear projections. -/
theorem euclidean:
    IsCompact S ∧ IsProbabilityMeasure ν ∧ (∀ (a:Pair) (x y:ℂ),dist (φ a x) (φ a y)=(1/4:ℝ)*dist x y) ∧
    (∀ a b:Pair,a≠b → Disjoint (φ a '' S) (φ b '' S)) ∧ S=⋃ a:Pair,φ a '' S ∧ ν=∑ w:Word 1,(4:ℝ≥0∞)⁻¹ • ν.map (φ (w 0)) ∧
    ∃ R:Set ℝ,IsGδ R ∧ Dense R ∧ ∀ t∈Ioo (1:ℝ) 2,t∈R →
    IsCompact (g t '' S) ∧ volume (g t '' S)=0 ∧ dimH (g t '' S)=1 ∧ ¬ν.map (g t)≪volume ∧
    (∀ y∈g t '' S,Tendsto (localSlope (ν.map (g t)) y) (𝓝[>] 0) (𝓝 1)) ∧ exactLocal (ν.map (g t)) 1:=by
  obtain ⟨cp,pr,_,_,_,R,gd,dn,every⟩:=OriginalDustPresentation.fourCorners
  letI:IsProbabilityMeasure OriginalDustPlanar.μ:=pr
  refine ⟨cp.image e.continuous,Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable,sim,(fun _ _ h=>separated h),components,weights,R,gd,dn,?_⟩
  intro t ht good
  rcases linearImage t with ⟨carrier,law⟩
  rw [←carrier,←law,(OriginalDustPlanar.project t).1,(OriginalDustPlanar.project t).2]
  exact every t ht good
#print axioms euclidean
#print axioms OriginalDustSharp.projection
#print axioms OriginalDustSharp.star
end ConditionalPowers.OriginalDustPaper
