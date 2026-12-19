import ConditionalPowers.OriginalGrassmannSourceLaw
import ConditionalPowers.OriginalStarMotion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
namespace ConditionalPowers.OriginalGraphArity
open PhysicalJointRows OriginalChartStrictness StoppedActiveCells TransverseParameterChart Real
open OriginalStarMotion
variable {X F:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Fixed finite list of upstream linear-observation data for one arity. Unconditioned genuine grid input, continuous dimension labels and the attained rank formula only; no star, graph, pin tuple or posterior occurs. -/
structure Data (s:ℕ) (ξ:Measure X) (e:X≃L[ℝ]F) (C:Set (X→L[ℝ]X)) {ι:Type*} (U:ι→Submodule ℝ F) (h:ι→ℝ) where
  dim:(X→L[ℝ](Fin s→ℝ))→ℝ
  joint:(X→L[ℝ](Option (Fin s)→ℝ))→ℝ
  hsc:LowerSemicontinuous fun M:F→L[ℝ]V s=>dim ((EuclideanTailCap.supMap s).comp (M.comp e.toContinuousLinearMap))
  hscJ:LowerSemicontinuous fun q:(F→L[ℝ]V s)×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap s).comp q.1) (innerSL ℝ q.2.val)).comp e.toContinuousLinearMap)
  invariant:∀ M B,B∈closure C → dim (M.comp B)=dim M
  invariantJ:∀ M B,B∈closure C → joint (M.comp B)=joint M
  low:∀ M i,dim (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i
  attained:∀ M,∃ i,dim (M.comp e.toContinuousLinearMap)=rk M (U i)+h i
  attainedJ:∀ M,∃ i,joint (M.comp e.toContinuousLinearMap)=rk M (U i)+h i
  grid:DimensionSourceCap.UniformGridInput ξ dim
  gridJ:DimensionSourceCap.UniformGridInput ξ joint
end ConditionalPowers.OriginalGraphArity
