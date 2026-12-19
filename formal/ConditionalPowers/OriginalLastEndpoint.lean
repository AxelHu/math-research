import ConditionalPowers.LastNodePotential
import ConditionalPowers.OriginalIncrementLaw
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real Metric
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalLastEndpoint
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry PhysicalJointRows ActualBlockCenters
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open ActualBlockUpdate
open NormalizedCopies
/-- The final-node Gaussian majorant follows from the two actual stopping
translations and conditional barycentres. Its constant depends only on
fixed copy count, embedding, radius and Gaussian parameter, not M, the
projection, terminal cell, offset, or base point. -/
theorem bound (ν:Measure (Addr A)) [IsFiniteMeasure ν]
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (P:F→L[ℝ]E k)
    (a M:ℝ) (hm:exp a≤M) (N Nt:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i))
    (ht:∀ i x,log M≤elapsed (d i) x (Nt i)) {q:ℕ} (hq:0<q) (α:ℝ) (hα:0≤α) :
    let W:=read d (fun _=>a) N hN pad
    let Tm:=read d (fun _=>log M) Nt ht pad
    let Z:=fun w=>P.ker.orthogonalProjection (emb (shift L b Nt pad w))
    let m:=fun (_:Fin q) i=>total (ProbabilityTheory.cond ν (W ⁻¹' {i})) Tm Z
    ∀ (f:Words A Nt→Words A N), (∀ x,f (Tm x)=W x) → ∀ (w:Fin q→Words A Nt),
      (∏ j,ν.real (Tm ⁻¹' {w j}))≠0 → ∀ y:P.ker,dist y (normalizedPosition (fun _=>Z) w)≤M⁻¹ →
      1≤exp (α*(1+q*(4*‖emb‖*R))^2)*exp (-α*‖exp a • (y-normalizedPosition m (fun j=>f (w j)))‖^2) := by
  classical
  intro W Tm Z m f hf w hw y hy
  let D:=2*‖emb‖*R*exp (-a)
  let c:=fun v=>P.ker.orthogonalProjection (emb (shift L b N pad v))
  have hc (x):‖Z (Tm x)-c (W x)‖≤D:=by
    change ‖P.ker.orthogonalProjection _-P.ker.orthogonalProjection _‖≤D
    rw [←map_sub];exact (P.ker.norm_orthogonalProjection_apply_le _).trans (TerminalWordDiameter.radius L b code rec d hL pad R hR hr emb a M hm N Nt hN ht x)
  have H (j:Fin q):‖exp a • (Z (w j)-m j (f (w j)))‖≤4*‖emb‖*R:=by
    have hn:ν.real (Tm ⁻¹' {w j})≠0:=fun hz=>hw (prod_eq_zero (mem_univ j) hz)
    have hh:=LastNodePotential.last_mean ν W (measurable_read _ _ _ _ _) Tm (measurable_read _ _ _ _ _) f hf Z c D hc (w j) hn
    rw [norm_smul_of_nonneg (exp_pos a).le]
    refine (mul_le_mul_of_nonneg_left hh (exp_pos a).le).trans_eq ?_
    dsimp only [D];rw [exp_neg];field_simp;ring
  have hM:0<M:=(exp_pos _).trans_le hm
  have hit:exp a*dist y (normalizedPosition (fun _=>Z) w)≤1:=(mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans ((mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hM.le)).trans_eq (mul_inv_cancel₀ hM.ne'))
  simpa only [normalizedPosition,Fintype.card_fin] using (LastNodePotential.terminal_factor hq (fun j=>Z (w j)) (fun j=>m j (f (w j))) (exp a) (4*‖emb‖*R) α (exp_pos _).le (by positivity) hα H y (by simpa only [normalizedPosition,Fintype.card_fin] using hit))
#print axioms bound
end ConditionalPowers.OriginalLastEndpoint
