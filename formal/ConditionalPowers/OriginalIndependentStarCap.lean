import ConditionalPowers.OriginalStarUniformTube
import ConditionalPowers.PinInvariantSlabs
import ConditionalPowers.PinSlabAddress
import Mathlib.Tactic
noncomputable section
open Set Metric Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalIndependentStarCap
open OriginalStarMotion OriginalStarRows
variable {X Z:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace Z]
local instance cX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance cK {s:ℕ} (P:X→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
variable {J:Type*} [Fintype J] [DecidableEq J] {T:J→Type*} [∀ j,NormedAddCommGroup (T j)] [∀ j,NormedSpace ℝ (T j)] [∀ j,FiniteDimensional ℝ (T j)] [∀ j,MeasurableSpace (T j)] [∀ j,BorelSpace (T j)] [∀ j,SecondCountableTopology (T j)]
/-- The power is chosen from the original independent pin laws before
any chart, compact motion rectangle, or stopping scale is selected.
Each arm may have its own alphabet, probabilities and affine system. -/
theorem product {W:J→Type*} [∀ j,Fintype (W j)]
    (ν:∀ j,Measure (T j)) [∀ j,IsProbabilityMeasure (ν j)] (p:∀ j,W j→ℝ≥0∞)
    (b':∀ j,W j→T j) (A':∀ j,W j→T j→L[ℝ]T j) (sur':∀ j i,Surjective (A' j i)) (contr:∀ j i,‖A' j i‖<1)
    (eq:∀ j,ν j=∑ i,p j i • (ν j).map (fun x=>b' j i+A' j i x)) (span:∀ j,PinSlab.Full (ν j)):
    ∃ α:ℝ,0<α ∧ ∀ {s:ℕ} (K:Set Z), IsCompact K →
    ∀
    (P₀:Z→X→L[ℝ]V s) (D₀:Z→(∀ j,T j)→L[ℝ](X→L[ℝ]V s)) (C:Z→X≃L[ℝ]X) (θ:Z→V s)
    (_hp:ContinuousOn P₀ K) (_hd:ContinuousOn D₀ K) (_hc:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
    (_hθ:ContinuousOn θ K) (_sur:∀ z∈K,Surjective (P₀ z)) (_hn:∀ z∈K,θ z≠0)
    (_mot:∀ z∈K,∀ i:Fin s,∃ t:(∀ j,T j),row (D₀ z t) i∉(P₀ z).toLinearMap.dualMap.range ∧
      ∀ j:Fin s,j≠i → row (D₀ z t) j=0)
    (A R K':ℝ),0<A → 0<R → 0≤K' →
    ∃ Γ:ℝ≥0∞,Γ<∞ ∧ ∀ z∈K,∀ (M:ℝ),0<M →
    ∀ (B:(∀ j,T j)≃L[ℝ](∀ j,T j)),‖B.symm.toContinuousLinearMap‖≤A → ∀ (p a:(∀ j,T j)),
    (∀ᵐ w ∂(Measure.pi ν),‖B (w-p)‖<R) → ∀ (P:(∀ j,T j)→X→L[ℝ]V s) (dP:(∀ j,T j)→(∀ j,T j)→L[ℝ](X→L[ℝ]V s)),
    P a=P₀ z → dP a=D₀ z →
    (∀ x∈ball a (M⁻¹*R),HasFDerivAt P (dP x) x) →
    (∀ x∈ball a (M⁻¹*R),‖dP x-dP a‖≤K'*‖x-a‖) →
    let Q:=(P a).comp (C z).toContinuousLinearMap
    let U':=fun w:(∀ j,T j)=>M • ((P (a+M⁻¹ • B (w-p))-P a).comp (C z).toContinuousLinearMap)
    ∀ y:X,(Measure.pi ν) {w|dist (Q.ker.subtypeL (Q.ker.orthogonalProjection ((U' w).adjoint (θ z)))) y≤M⁻¹}≤
      Γ*ENNReal.ofReal (M^(-α)):=by
  obtain ⟨S,α,_,hα,slabs⟩:=PinSlab.product ν p b' A' sur' contr eq span
  refine ⟨α,hα,?_⟩
  intro s K comp P₀ D₀ C θ hp hd hc hθ sur hn mot A R K' hA hR hK'
  obtain ⟨Γ,fin,cap⟩:=OriginalStarUniformTube.cap K comp P₀ D₀ C θ hp hd hc hθ sur hn mot S α A R K' hα.le hA hR hK'
  exact ⟨Γ,fin,fun z hz M hm=>cap z hz M hm (Measure.pi ν) (by simp) slabs⟩
#print axioms product
end ConditionalPowers.OriginalIndependentStarCap
