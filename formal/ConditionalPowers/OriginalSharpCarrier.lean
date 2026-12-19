import ConditionalPowers.OriginalSharpProjection
import ConditionalPowers.OriginalAhlforsSharp
import Mathlib.Tactic
noncomputable section
open Function Set Metric Filter Topology MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalSharpCarrier
open OriginalSharpModel OriginalSharpProjection OriginalAhlforsSharp FibreMeasure
variable {Z:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
theorem dimensions (μ:Measure Z) [IsProbabilityMeasure μ] (S:Set Z) (car:∀ᵐ x ∂μ,x∈S) {s:ℝ} (hs:0≤s) (b:Bounds μ S s):
    exactLocal μ s ∧ dimH S=ENNReal.ofReal s:=by
  have ed:exactLocal μ s:=by
    obtain ⟨l,u,δ,hl,hu,hd,all⟩:=b
    filter_upwards [car] with x hx
    apply OriginalCantorDimension.slope x s l u hl hu
    have small:∀ᶠ r:ℝ in 𝓝[>] 0,r<δ:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)
    filter_upwards [small,self_mem_nhdsWithin] with r rδ r0;exact all x hx r r0 rδ.le
  refine ⟨ed,le_antisymm ?_ ?_⟩
  · apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal _ hs]
    exact boundedMeasure μ S hs b
  · apply mass_lower _ ed
    have mass:μ S=1:=by rw [←measure_univ (μ:=μ)];exact measure_congr (eventuallyEq_univ.mpr car)
    rw [mass];exact one_ne_zero
def cubeChart (a c:ℕ):(Fin (a+c)→ℝ)≃L[ℝ](E a×E c):=ContinuousLinearEquiv.ofFinrankEq (by simp [E,Module.finrank_prod])
def embed (a c d:ℕ):((E a×E c)×ℝ)→L[ℝ]X a c d:=
  ((injectCube a c d).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)) +
    (ContinuousLinearMap.snd ℝ (E a×E c) ℝ).smulRight (axis a c d)
theorem read (a c d:ℕ) (v:(E a×E c)×ℝ):
    split a c d (embed a c d v)=((v.1.1,v.2),(v.1.2,0)):=by
  change split a c d ((split a c d).symm ((v.1.1,0),(v.1.2,0))+v.2 • (split a c d).symm ((0,1),(0,0)))=_
  rw [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply];ext <;> simp
theorem injective (a c d:ℕ):Injective (embed a c d):=by
  intro u v eq
  have coords:=congrArg (split a c d) eq
  rw [read,read] at coords
  exact Prod.ext (Prod.ext (congrArg (fun z:Y a×T c d=>z.1.1) coords) (congrArg (fun z:Y a×T c d=>z.2.1) coords)) (congrArg (fun z:Y a×T c d=>z.1.2) coords)
#print axioms dimensions
#print axioms injective
end ConditionalPowers.OriginalSharpCarrier
