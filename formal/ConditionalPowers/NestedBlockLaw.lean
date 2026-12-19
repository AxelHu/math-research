import ConditionalPowers.ActualBlockUpdate
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory
open scoped Classical ENNReal
namespace ConditionalPowers.NestedBlockLaw
open ActualBlockCenters ActualBlockUpdate
variable {X I U V:Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mean used in the covariance test is the actual next-node
conditional mean, even on atoms of zero mass (both sides are zero).
No conditional independence or tower stationarity is assumed. -/
theorem conditional_mean (μ:Measure X) [IsFiniteMeasure μ] (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T)
    (Z:U→V) (i:I) : mean μ G T Z i=total (ProbabilityTheory.cond μ (G ⁻¹' {i})) T Z := by
  unfold mean total;apply sum_congr rfl;intro u _
  have h:((fun x=>(G x,T x)) ⁻¹' {(i,u)})=(G ⁻¹' {i})∩(T ⁻¹' {u}):=by ext x;simp
  rw [row_eq μ G hG T hT,mass,h,measureReal_def (μ:=ProbabilityTheory.cond μ _),
    ProbabilityTheory.cond_apply (hG (measurableSet_singleton _)),ENNReal.toReal_mul,ENNReal.toReal_inv]
  congr 1;change _= (μ.real _)⁻¹ * μ.real _;rw [div_eq_mul_inv,mul_comm]

theorem nested (μ:Measure X) [IsFiniteMeasure μ] (C:Set X) (hC:MeasurableSet C)
    (G:X→I) (hG:Measurable G) (T:X→U) (hT:Measurable T) (Z:U→V) (i:I) (hi:G ⁻¹' {i}⊆C) :
    let θ:=ProbabilityTheory.cond μ C
    μ.real (G ⁻¹' {i})=μ.real C*row θ G T i ∧ mean θ G T Z i=total (ProbabilityTheory.cond μ (G ⁻¹' {i})) T Z := by
  intro θ
  have he:C∩(G ⁻¹' {i})=G ⁻¹' {i}:=Set.inter_eq_right.mpr hi
  have h:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hC (G ⁻¹' {i}) μ)
  rw [ENNReal.toReal_mul,he] at h
  constructor
  · rw [row_eq θ G hG T hT,mul_comm];exact h.symm
  rw [conditional_mean θ G hG T hT Z i]
  unfold θ
  rw [ProbabilityTheory.cond_cond_eq_cond_inter hC (hG (measurableSet_singleton _)) μ,he]

omit [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- A child label compatible with the chosen parent has its entire
original fibre there, not merely a positive-probability intersection. -/
theorem fiber {J:Type*} (W:X→J) (G:X→I) (p:I→J) (hf:∀ x,p (G x)=W x) (i:I) :
    G ⁻¹' {i}⊆W ⁻¹' {p i} := by
  intro x hx;change G x=i at hx;change W x=p i;rw [←hf,hx]
#print axioms conditional_mean
#print axioms nested
end ConditionalPowers.NestedBlockLaw
