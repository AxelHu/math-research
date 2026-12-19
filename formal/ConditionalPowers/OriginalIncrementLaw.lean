import ConditionalPowers.ActualBlockUpdate
import ConditionalPowers.OriginalConditionalBlock
import ConditionalPowers.ActualBlockSpread
import ConditionalPowers.TerminalWordDiameter
import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.CompactKernelFrame
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real Metric
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalIncrementLaw
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry PhysicalJointRows ActualBlockCenters
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open ActualBlockUpdate
/-- The genuine parent law is the full pre-deletion cell law conditioned
on the ordinary prefix. Its next-block increments have centered mean,
a scale-independent support bound, and on every original nondeficient
node the full covariance lower bound in the actual kernel space. -/
theorem law (ν:Measure (Addr A)) [IsFiniteMeasure ν]
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (P:F→L[ℝ]E k)
    (a u J M:ℝ) (hu:0≤u) (hm:exp (a+u)≤M)
    (N₀ N Nt:I→ℕ) (h₀:∀ i x,a≤elapsed (d i) x (N₀ i))
    (hN:∀ i x,a+u≤elapsed (d i) x (N i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i))
    (hrem:(4*‖emb‖*R*exp (-u))^2≤((exp J)⁻¹)^2/8) (i₀:Words A N₀) :
    let W:=read d (fun _=>a) N₀ h₀ pad
    let C:=W ⁻¹' {i₀}
    let θ:=ProbabilityTheory.cond ν C
    let G:=read d (fun _=>a+u) N hN pad
    let Tm:=read d (fun _=>log M) Nt ht pad
    let Z:=fun w=>emb (shift L b Nt pad w)
    let Z':=fun w=>P.ker.orthogonalProjection (Z w)
    let p:=row θ G Tm
    let z:=inc θ G Tm Z' (exp a)
    ν C≠0 → (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∀ i,‖z i‖≤4*‖emb‖*R) ∧
      (∀ ξ:P.ker,∑ i,p i*⟪ξ,z i⟫=0) ∧
      ((∀ (v:F),‖v‖=1 → P v=0 → ∀ t:ℝ,θ.real {x | |exp a*innerSL ℝ v (Z (Tm x))-t|≤(exp J)⁻¹}≤3/4) →
       ∀ ξ:P.ker,(((exp J)⁻¹)^2/8)*‖ξ‖^2≤∑ i,p i*⟪ξ,z i⟫^2) := by
  classical
  intro W C θ G Tm Z Z' p z hpos
  letI : IsProbabilityMeasure θ:=ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hmG:Measurable G:=measurable_read _ _ _ _ _
  have hmT:Measurable Tm:=measurable_read _ _ _ _ _
  let c:=P.ker.orthogonalProjection (emb (shift L b N₀ pad i₀))
  let D:=2*‖emb‖*R*exp (-a)
  have h₁:exp a≤M:=(exp_le_exp.mpr (le_add_of_nonneg_right hu)).trans hm
  have hr':∀ w,θ.real (Tm ⁻¹' {w})≠0 → ‖Z' w-c‖≤D:=by
    intro w hw
    obtain ⟨x,hx,hw'⟩:=ActualBlockUpdate.terminal_witness ν C ((measurable_read _ _ _ _ _) (measurableSet_singleton _)) Tm w hw
    have eq:W x=i₀:=hx
    have H:=TerminalWordDiameter.radius L b code rec d hL pad R hR hr emb a M h₁ N₀ Nt h₀ ht x
    change ‖Z (Tm x)-emb (shift L b N₀ pad (W x))‖≤D at H
    rw [eq,hw'] at H
    change ‖P.ker.orthogonalProjection _-P.ker.orthogonalProjection _‖≤D
    rw [←map_sub];exact (P.ker.norm_orthogonalProjection_apply_le _).trans H
  have H:=increments θ G hmG Tm hmT Z' (exp a) (exp_pos _).le c D (by dsimp [D];positivity) hr'
  have eD:2*exp a*D=4*‖emb‖*R:=by
    dsimp [D];rw [exp_neg];field_simp;ring
  refine ⟨fun i=>sum_nonneg (fun _ _=>measureReal_nonneg),sum_row θ G hmG Tm hmT,fun i=>(H.1 i).trans_eq eD,H.2,?_⟩
  intro hgood
  have unit (v:P.ker) (hv:‖v‖=1):((exp J)⁻¹)^2/8≤∑ i,p i*⟪v,z i⟫^2:=by
    let t:=exp a*⟪v,total θ Tm Z'⟫
    have V:=OriginalConditionalBlock.variance θ L b code rec d hL pad R hR hr emb P a u J M hm N Nt hN ht hrem hgood v hv t
    refine V.trans_eq (sum_congr rfl (fun i _=>?_))
    change θ.real (G ⁻¹' {i})*(exp a*⟪v,mean θ G Tm Z' i⟫-t)^2=p i*⟪v,inc θ G Tm Z' (exp a) i⟫^2
    rw [←row_eq θ G hmG Tm hmT]
    by_cases hz:p i=0
    · change p i*_=p i*_;simp [hz]
    have hh:row θ G Tm i≠0:=hz
    simp only [inc,if_neg hh,real_inner_smul_right,inner_sub_right,t,p,mul_sub]
  intro ξ
  by_cases hz:ξ=0
  · simp [hz]
  let v:=‖ξ‖⁻¹ • ξ
  have hξ:=norm_pos_iff.mpr hz
  have hv:‖v‖=1:=by rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)),inv_mul_cancel₀ hξ.ne']
  have he:ξ=‖ξ‖ • v:=by
    change ξ=‖ξ‖ • (‖ξ‖⁻¹ • ξ)
    rw [smul_smul,mul_inv_cancel₀ hξ.ne',one_smul]
  apply (mul_le_mul_of_nonneg_right (unit v hv) (sq_nonneg ‖ξ‖)).trans
  rw [sum_mul]
  apply sum_le_sum;intro i _
  rw [show ⟪ξ,z i⟫=‖ξ‖*⟪v,z i⟫ by conv_lhs=>rw [he,real_inner_smul_left]]
  apply le_of_eq;ring
#print axioms law
end ConditionalPowers.OriginalIncrementLaw
