import ConditionalPowers.ActualBlockSpread
import ConditionalPowers.TerminalWordDiameter
import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.CompactKernelFrame
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real Metric
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalConditionalBlock
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry PhysicalJointRows ActualBlockCenters
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

/-- Nondeficiency under the actual doubly conditioned terminal law yields
a block lower variance on the *conditional means* of true descendant
nodes. The center can in particular be the parent conditional mean.
The remaining geometric variance is uniformly O(exp(-2u)); no lower
bound on the terminal cell, parent or child probability is used. -/
theorem variance (θ:Measure (Addr A)) [IsProbabilityMeasure θ]
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (P:F→L[ℝ]E k)
    (a u J M:ℝ) (hm:exp (a+u)≤M)
    (N Nt:I→ℕ) (hN:∀ i x,a+u≤elapsed (d i) x (N i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i))
    (hrem:(4*‖emb‖*R*exp (-u))^2≤((exp J)⁻¹)^2/8) :
    let G:=read d (fun _=>a+u) N hN pad
    let Tm:=read d (fun _=>log M) Nt ht pad
    let Z:=fun w=>emb (shift L b Nt pad w)
    let Z':=fun w=>P.ker.orthogonalProjection (Z w)
    (∀ (v:F),‖v‖=1 → P v=0 → ∀ t:ℝ,θ.real {x | |exp a*innerSL ℝ v (Z (Tm x))-t|≤(exp J)⁻¹}≤3/4) →
    ∀ ξ:P.ker,‖ξ‖=1 → ∀ t:ℝ, ((exp J)⁻¹)^2/8≤∑ i,θ.real (G ⁻¹' {i})*(exp a*⟪ξ,mean θ G Tm Z' i⟫-t)^2 := by
  intro G Tm Z Z' hspread ξ hξ t
  let C:=fun i=>P.ker.orthogonalProjection (emb (shift L b N pad i))
  let D:=2*‖emb‖*R*exp (-(a+u))
  have hD:∀ x,‖Z' (Tm x)-C (G x)‖≤D := by
    intro x
    change ‖P.ker.orthogonalProjection _-P.ker.orthogonalProjection _‖≤_
    rw [←map_sub]
    exact (P.ker.norm_orthogonalProjection_apply_le _).trans (TerminalWordDiameter.radius L b code rec d hL pad R hR hr emb (a+u) M hm N Nt hN ht x)
  apply ActualBlockSpread.spread θ G (measurable_read _ _ _ _ _) Tm (measurable_read _ _ _ _ _) Z' C ξ hξ (exp a) (exp J)⁻¹ D t (exp_pos _).le (by positivity) hD
  · simpa only [Z',Submodule.inner_orthogonalProjection_eq_of_mem_left,innerSL_apply_apply] using hspread ξ.val hξ ξ.property t
  · have he:exp a*exp (-(a+u))=exp (-u):=by rw [←exp_add];congr 1;ring
    have eq:2*exp a*D=4*‖emb‖*R*exp (-u):=by dsimp [D];rw [←he];ring
    rwa [eq]
#print axioms variance
end ConditionalPowers.OriginalConditionalBlock
