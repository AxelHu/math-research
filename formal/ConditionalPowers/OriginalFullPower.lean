import ConditionalPowers.DeficiencyDecide
import ConditionalPowers.OriginalFewHistories
import ConditionalPowers.OriginalRetainedEvent
import ConditionalPowers.OriginalCellAssembly
import ConditionalPowers.StrictCountingParameters
import ConditionalPowers.FixedKernelFrame
import ConditionalPowers.OrthogonalChartBalls
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.OriginalFullPower
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open PhysicalJointRows

open TrueStopHorizon HistoryConcentration

open StoppedActiveCells StoppedCellWeights NormalizedCopies PowerExpansion DyadicEnergy StoppedFloorCells
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe
/-- Original Proposition 3.1 with the entropy and frame inputs named in
Section 2. The dimension tolerance is chosen before the compact family.
The same positive integer convolution power works for all centers and
all terminal scales. The only deleted objects are whole terminal words,
and each cell is normalized by its mass before any word is discarded. -/
theorem flatten (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k l:ℕ} (hk:0<k) (hl:0<l) (hdim:Module.finrank ℝ F=k+l)
    (δ η:ℝ) (hδ:0<δ) (hη:0<η) (hηl:η≤l)
    (D₀:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (D₁:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (Γ:Set ((∀ i,T i)→L[ℝ](∀ i,T i))) (hword:frames L d pad⊆Γ)
    (hclosed:∀ F∈closure Γ,Function.Bijective F → F∈Γ)
    (hΓ₀:∀ P F,F∈Γ → D₀ (P.comp F)=D₀ P) (hΓ₁:∀ P F,F∈Γ → D₁ (P.comp F)=D₁ P) :
    let μ:=addressLaw p
    let ξ:=μ.map (eval code)
    UniformGridInput ξ D₀ → UniformGridInput ξ D₁ →
    ∃ ρ:ℝ,0<ρ ∧ ∀ (S:Set (F→L[ℝ]E k)),IsCompact S → (∀ P∈S,Function.Surjective P) →
      (∀ P∈S,(k:ℝ)-ρ<D₀ (((EuclideanTailCap.supMap k).comp P).comp emb)) →
      (∀ P∈S,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)+δ<D₁ ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb)) →
      ∃ q:ℕ,0<q ∧ ∃ e:ℝ,0<e ∧ ∃ C₀:ℝ,0≤C₀ ∧ ∃ K:ℝ,0≤K ∧ ∀ P∈S,∀ M:ℝ,1≤M →
      ∀ (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let Tm:=read d (fun _=>log M) Nt ht pad
      let p₀:=fun w=>μ.real (Tm ⁻¹' {w})
      let Z:=fun w=>emb (shift L b Nt pad w)
      let lab:=label (fun w=>M • P (Z w))
      ∃ bad:Finset (Words A Nt),
        μ.real (Tm ⁻¹' (bad:Set _))≤C₀*M^(-e) ∧
        let h:=fun w=>if w∈bad then 0 else p₀ w
        ∀ c, let V:=active lab h c
             let pc:=fun i:V=>kept lab p₀ h c i.val
             ∀ (Tr:F→L[ℝ]E l), (∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) →
             ∀ y,atomic (fun u:Fin q→V=>ENNReal.ofReal (powerWeight pc u))
               (powerPosition (fun i:V=>Tr (Z i.val))) (closedBall y M⁻¹)≤ENNReal.ofReal (K*M^(-((l:ℝ)-η))) := by
  classical
  intro μ ξ h₀ h₁
  obtain ⟨γ,hγ,hMargin,ρ,hρ,_,hρ',τ,hτ,hγτ,hτ'⟩:=StrictCountingParameters.choose k l hk hl δ η hδ hη
  refine ⟨ρ,hρ,?_⟩
  intro S hS hs hD₀ hD₁
  obtain ⟨J,hJ,e,he,C₀,hC₀,Hfew⟩:=OriginalFewHistories.few p L b code hE rec d hL hmin hd hB hmax pad R hR hr emb S hS ρ δ τ γ hρ.le hδ hτ hγ hγτ hρ' hτ' D₀ D₁ hD₀ hD₁ Γ hword hclosed hΓ₀ hΓ₁ h₀ h₁
  obtain ⟨q,hq,K,hK,Hball⟩:=OriginalRetainedEvent.small_ball L b code rec d hL hmin hd pad R hR hr emb l hl J η hJ hη hηl γ hγ.le hMargin
  refine ⟨q,hq,e,he,C₀,hC₀,K,hK,?_⟩
  intro P hP M hM Nt ht Tm p₀ Z lab
  let N:=⌊log M/J⌋₊
  let cell:=fun x=>tag (M • P (Z (Tm x)))
  let W:=fun n=>read d (fun _=>time J n) (fun _=>⌈time J n/bmin⌉₊) (PhysicalSimilarityCriterion.horizon hmin d hd (time J n)) pad
  let θ:=fun x n=>ProbabilityTheory.cond (ProbabilityTheory.cond μ (cell ⁻¹' {cell x})) (W n ⁻¹' {W n x})
  let dirs:Type _ :={v:F // ‖v‖=1 ∧ P v=0}×ℝ
  let deficient:=fun x n=>∃ v:dirs,(3/4:ℝ)<(θ x n).real {w | |exp (time J n)*innerSL ℝ v.1.val (Z (Tm w))-v.2|≤(exp J)⁻¹}
  obtain ⟨bad,hd₀,hdel⟩:=Hfew P hP M hM Nt ht
  have hkeep:∀ x,Tm x∉bad → ∑ n∈range N,bit (decide (deficient x n))≤γ*N:=by
    intro x hx;exact le_of_not_ge (fun H=>hx ((hd₀ x).2 H))
  have hdim':Module.finrank ℝ P.ker=l:=by
    have hK:Module.finrank ℝ (E k)=k:=finrank_euclideanSpace_fin
    rw [FixedKernelFrame.dimension P (hs P hP),hdim,hK];omega
  refine ⟨bad,hdel,?_⟩
  intro h c V pc
  let Q:=P.ker.orthogonalProjection
  letI : MeasurableSpace P.ker:=borel P.ker
  letI : BorelSpace P.ker:=⟨rfl⟩
  intro Tr hTr y
  refine OrthogonalChartBalls.atomic_power q (fun u:Fin q→V=>ENNReal.ofReal (powerWeight pc u)) (fun i:V=>Z i.val) Q Tr hTr M⁻¹ _ ?_ y
  refine OriginalCellAssembly.assemble (V:=P.ker) μ Tm (measurable_read _ _ _ _ _) lab bad (fun w=>Q (Z w)) c q hq M⁻¹
    (K*M^(-((l:ℝ)-η))) (inv_nonneg.mpr (zero_le_one.trans hM)) (mul_nonneg hK (rpow_nonneg (zero_le_one.trans hM) _))
    (fun x=>∑ n∈range N,bit (decide (deficient x n))≤γ*N) hkeep h (fun w hw=>if_pos hw) (fun w hw=>if_neg hw) ?_
  intro hB E y hit Hret
  let Bc:={x|lab (Tm x)=c}
  let ν:=ProbabilityTheory.cond μ Bc
  letI : IsProbabilityMeasure ν:=ProbabilityTheory.cond_isProbabilityMeasure hB
  refine Hball (k:=k) P hdim' ν M hM Nt ht E y hit ?_
  intro z hz hm j
  obtain ⟨x,hx,hc,Hx⟩:=Hret z hz hm j
  refine ⟨x,hx,le_trans (le_of_eq ?_) Hx⟩
  apply sum_congr rfl;intro n _
  have eCell:cell ⁻¹' {cell x}=Bc:=by
    ext u;change cell u=cell x ↔ lab (Tm u)=c
    rw [←hc];change (lab (Tm u)).val=(lab (Tm x)).val ↔ lab (Tm u)=lab (Tm x)
    exact ⟨fun e=>Subtype.ext e,fun e=>congrArg Subtype.val e⟩
  have heq:(¬∀ v:F,‖v‖=1 → P v=0 → ∀ s:ℝ,(ProbabilityTheory.cond ν (W n ⁻¹' {W n x})).real
     {w | |exp (time J n)*innerSL ℝ v (Z (Tm w))-s|≤(exp J)⁻¹}≤3/4) ↔ deficient x n := by
    dsimp only [deficient,θ];rw [eCell]
    push Not
    constructor
    · rintro ⟨v,hv,hv',t,H⟩;exact ⟨(⟨v,hv,hv'⟩,t),H⟩
    · rintro ⟨⟨v,t⟩,H⟩;exact ⟨v.val,v.property.1,v.property.2,t,H⟩
  apply congrArg bit;exact DeficiencyDecide.same _ _ _ _ heq
#print axioms flatten
end ConditionalPowers.OriginalFullPower
