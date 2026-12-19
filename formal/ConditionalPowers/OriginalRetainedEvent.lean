import ConditionalPowers.DeficiencyDecide
import ConditionalPowers.ActualOffsetUnion
import ConditionalPowers.ActualOffsetRate
import ConditionalPowers.OriginalWeightedPotential
import ConditionalPowers.OriginalLastEndpoint
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1100000
open Set Finset MeasureTheory Real Metric
open scoped NNReal Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalRetainedEvent
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry PhysicalJointRows ActualBlockCenters
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open ActualBlockUpdate
open UniformCopyStep NormalizedCopies
open ActualOffsetClock TrueStopHorizon HistoryConcentration
/-- Every actual terminal event whose positive labels have few deficient
ordinary prefixes and whose normalized independent sum falls in the
specified terminal ball has the full transverse power. There is no
Gaussian row, covariance, offset-cost, or endpoint-mass input. -/
theorem small_ball
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) (l:ℕ) (hl:0<l) (J η:ℝ) (hJ:0<J) (hη:0<η) (hηl:η≤l) (γ:ℝ) (hγ:0≤γ) (hMargin:2*(l:ℝ)*γ<η/4) :
    ∃ q:ℕ,0<q ∧ ∃ K:ℝ,0≤K ∧ ∀ {k:ℕ} (P:F→L[ℝ]E k),Module.finrank ℝ P.ker=l →
      ∀ (ν:Measure (Addr A)) [IsProbabilityMeasure ν] (M:ℝ),1≤M →
      ∀ (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let Tm:=read d (fun _=>log M) Nt ht pad
      let Z:=fun w=>emb (shift L b Nt pad w)
      let Z':=fun w=>P.ker.orthogonalProjection (Z w)
      let N:=⌊log M/J⌋₊
      let W:=fun t:ℝ=>read d (fun _=>t) (fun _=>⌈t/bmin⌉₊) (PhysicalSimilarityCriterion.horizon hmin d hd t) pad
      let good:=fun t v=>∀ x:F,‖x‖=1 → P x=0 → ∀ s:ℝ,(ProbabilityTheory.cond ν ((W t) ⁻¹' {v})).real
        {w | |exp t*innerSL ℝ x (Z (Tm w))-s|≤(exp J)⁻¹}≤3/4
      let p:=fun z:Fin q→Words A Nt=>∏ j,ν.real (Tm ⁻¹' {z j})
      ∀ (E:Finset (Fin q→Words A Nt)) (y:P.ker),
      (∀ z∈E,p z≠0 → dist y (normalizedPosition (fun _=>Z') z)≤M⁻¹) →
      (∀ z∈E,p z≠0 → ∀ j,∃ x,Tm x=z j ∧
        ∑ n∈range N,bit (decide (¬good (time J n) (W (time J n) x)))≤γ*N) →
      (∑ z∈E,p z)≤K*M^(-((l:ℝ)-η)) := by
  classical
  obtain ⟨α,hα,C,hC,h,hh,hloss,q,hq,Hstep⟩:=OriginalWeightedPotential.step L b code rec d hL pad R hR hr emb l hl J η hJ hη hηl
  let e:=(h:ℝ)*J*((l:ℝ)-η/3)
  let A₀:=exp (α*(1+(q:ℝ)*(4*‖emb‖*R))^2)
  let K₁:=(h:ℝ)*A₀*exp e*exp (J*((l:ℝ)-η))
  let K₀:=exp ((h:ℝ)*J*((l:ℝ)-η))
  refine ⟨q,hq,max K₀ K₁,(exp_pos _).le.trans (le_max_left ..),?_⟩
  intro k P hdim ν _ M hM Nt ht Tm Z Z' N W good p E y hit few
  let m:=fun (t:ℝ) (_:Fin q) v=>total (ProbabilityTheory.cond ν ((W t) ⁻¹' {v})) Tm Z'
  let H:=fun (t:ℝ) v=>exp (-α*‖exp t • (y-normalizedPosition (m t) v)‖^2)
  have htm:Measurable Tm:=measurable_read _ _ _ _ _
  have hpos:0<M:=zero_lt_one.trans_le hM
  have hpow:0≤M^(-((l:ℝ)-η)):=rpow_nonneg hpos.le _
  by_cases hs:N<h
  · have ht':(∑ i,ν.real (Tm ⁻¹' {i}))=1:=by
      simpa only [Finset.coe_univ,Set.preimage_univ,probReal_univ] using sum_measureReal_preimage_singleton (μ:=ν) (f:=Tm) univ (fun _ _=>htm (measurableSet_singleton _))
    have hsum:(∑ i,p i)=1:=by dsimp only [p];rw [←Fintype.prod_sum (fun (_:Fin q) i=>ν.real (Tm ⁻¹' {i}))];simp [ht']
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _=>prod_nonneg (fun _ _=>measureReal_nonneg))).trans
      (hsum.le.trans ((ActualOffsetRate.short hM hJ hηl hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hpow)))
  have hH t v:H t v≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _))
  have he:0≤e:=by dsimp [e];exact mul_nonneg (mul_nonneg (Nat.cast_nonneg h) hJ.le) (by linarith)
  have hsum:=ActualOffsetUnion.bound ν Tm htm W (fun _=>measurable_read _ _ _ _ _) (fun t v=>¬good t v)
    hq hh M J C e A₀ γ (zero_le_one.trans hC) he (exp_pos _).le H (fun _ _=>(exp_pos _).le) hH E (by
      intro z hz hp j;obtain ⟨x,hx,H⟩:=few z hz hp j;refine ⟨x,hx,le_trans (le_of_eq ?_) H⟩
      apply sum_congr rfl;intro n _;apply congrArg bit;exact DeficiencyDecide.same _ _ _ _ Iff.rfl)
  have hd':∀ r:Fin h,r.val≤N:=fun r=>r.isLt.le.trans (Nat.le_of_not_gt hs)
  have hfin:=hsum (by
    intro r a len
    obtain ⟨par,f,hpar,hf⟩:=ActualOffsetClock.factors hmin d hd pad hJ hM hh (hd' r) Nt ht
    refine ⟨par,f,hpar,hf,?_,?_⟩
    · intro z hz hp
      have hm:exp (a len)≤M:=(exp_le_exp.mpr (ActualOffsetClock.le_log hJ hM hh (hd' r) len le_rfl)).trans_eq (exp_log hpos)
      exact OriginalLastEndpoint.bound ν L b code rec d hL pad R hR hr emb P (a len) M hm _ Nt
        (PhysicalSimilarityCriterion.horizon hmin d hd _) ht hq α hα.le (f len) (hf len le_rfl) z hp y (hit z hz hp)
    · intro n hn v
      have hm:exp (a (n+1))≤M:=(exp_le_exp.mpr (ActualOffsetClock.le_log hJ hM hh (hd' r) (n+1) hn)).trans_eq (exp_log hpos)
      have hh':=Hstep P hdim ν (a n) M hm _ _ Nt (PhysicalSimilarityCriterion.horizon hmin d hd _) (PhysicalSimilarityCriterion.horizon hmin d hd _) ht v (par n) (hpar n) y
      convert hh' using 1
      · apply sum_congr ?_ (fun _ _=>rfl)
        exact @Finset.filter_congr_decidable _ _ _ _ _
      · simp only [decide_eq_true_eq,not_not,e,H,m,good,W,Z,Z',Tm]
    )
  refine hfin.trans ?_
  calc
    _ ≤ ∑ _r:Fin h,A₀*(exp e*exp (J*((l:ℝ)-η))*M^(-((l:ℝ)-η))):=by
      apply sum_le_sum;intro r _
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (ActualOffsetRate.cost hh hM hJ hC hη hηl hγ hloss hMargin r.val) (exp_pos _).le
    _ = K₁*M^(-((l:ℝ)-η)):=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,K₁];ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right ..) hpow
#print axioms small_ball
end ConditionalPowers.OriginalRetainedEvent
