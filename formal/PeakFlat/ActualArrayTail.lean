import PeakFlat.ArraySubgaussianTail
import PeakFlat.ActualArray
import Mathlib.Tactic

/-! Uniform Gaussian tail of the genuine normalized product law. -/
noncomputable section
namespace PeakFlat.ActualArrayTail
open MeasureTheory Measure Set Module
open ActualArray ArraySubgaussianTail
open scoped RealInnerProductSpace NNReal

variable {V W I : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [Nontrivial W]

theorem actual_array_tail
    (ν : Measure V) [IsProbabilityMeasure ν]
    (R D : ℝ≥0) (hν : ∀ᵐ x ∂ν,‖x‖≤(R:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (L : I→V→L[ℝ] W) (hL : ∀ i,‖L i‖≤(D:ℝ)/Real.sqrt (Fintype.card I))
    {s : ℝ} (hs : 0≤s) :
    (arrayLaw ν L).real {x : W | s≤‖x‖} ≤
      2*(finrank ℝ W : ℝ)*Real.exp (-(s/(finrank ℝ W : ℝ))^2/(2*((R*D:ℝ≥0):ℝ)^2)) := by
  rw [arrayLaw,measureReal_def,Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const continuous_norm.measurable)]
  change (Measure.pi (fun _ : I=>ν)).real {x : I→V | s≤‖∑ i,L i (x i)‖}≤_
  have hNorm (i : I) : ∀ᵐ x ∂ν,‖L i x‖≤((R*D:ℝ≥0):ℝ)/Real.sqrt (Fintype.card I) := by
    filter_upwards [hν] with x hx
    refine ((L i).le_opNorm x).trans ((mul_le_mul (hL i) hx (norm_nonneg _) (by positivity)).trans_eq ?_)
    push_cast
    ring
  refine vector_sum_subgaussian (fun _ : I=>ν) (fun i=>L i) (fun i=>(L i).continuous.measurable)
    (R*D) hNorm (fun i v=>?_) hs
  simp_rw [← (L i).adjoint_inner_left]
  exact hCenter _

#print axioms actual_array_tail
end PeakFlat.ActualArrayTail
