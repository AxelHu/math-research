import ConditionalPowers.FibreMeasure
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Function Topology
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphEmpty
open FibreMeasure
theorem zero_dimension {X:Type*} [MetricSpace X] [MeasurableSpace X] [Subsingleton X] (μ:Measure X) [IsProbabilityMeasure μ]:exactLocal μ 0:=by
  apply ae_of_all;intro x
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [show ∀ᶠ r:ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin] with r hr
  have ball':ball x r=univ:=by ext y;simp [mem_ball,Subsingleton.elim y x,hr]
  simp [localSlope,ball',measureReal_def]
/-- An isolated added vertex has no observed edges: the output is empty Euclidean volume, and the genuine vertical conditional is the unrestricted vertex law. -/
theorem no_edges {X:Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] (μ:Measure X) [IsProbabilityMeasure μ] (f:X→Fin 0→ℝ):
    μ.map f=volume ∧ ∀ᵐ w ∂μ.map f,condDistrib id f μ w=μ:=by
  let u:Fin 0→ℝ:=0
  have hf:f=fun _=>u:=funext fun _=>Subsingleton.elim _ _
  rw [hf]
  have law:μ.map (fun _:X=>u)=Measure.dirac u:=by simp [Measure.map_const]
  refine ⟨law.trans (Measure.volume_pi_eq_dirac u).symm,?_⟩
  let K:=Kernel.const (Fin 0→ℝ) μ
  suffices h:condDistrib id (fun _:X=>u) μ=ᵐ[μ.map (fun _:X=>u)] K from h
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_const measurable_id
  rw [law,show K=Kernel.const (Fin 0→ℝ) μ from rfl,Measure.compProd_const,Measure.dirac_prod]
  rfl
#print axioms zero_dimension
#print axioms no_edges
end ConditionalPowers.OriginalGraphEmpty
