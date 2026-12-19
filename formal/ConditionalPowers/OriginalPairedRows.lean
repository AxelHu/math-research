import ConditionalPowers.OriginalOrdinaryTest
import ConditionalPowers.TwoObservationMarks
import ConditionalPowers.FewHistoryPower
import ConditionalPowers.OriginalSimultaneousCaps
import ConditionalPowers.TerminalParentTest
import ConditionalPowers.RelativeChildRead
import ConditionalPowers.FeasibleOrdinaryChild
import ConditionalPowers.DimensionSourceCap
import ConditionalPowers.InvertibleFrames
import ConditionalPowers.ActualPastLaw
import ConditionalPowers.AllRadiusChildren
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 850000
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.OriginalPairedRows
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open PhysicalJointRows

/-- Construct the two families and then choose one large time step.
The two previsible marks are united at each parent before prescribing
a terminal cell or choosing a transverse witness. -/
theorem rows (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (S:Set (F→L[ℝ]E k)) (hS:IsCompact S)
    (ρ δ τ gain:ℝ) (hτ:0<τ) (hgain:0<gain)
    (D₀:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (D₁:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hD₀:∀ P∈S,(k:ℝ)-ρ<D₀ (((EuclideanTailCap.supMap k).comp P).comp emb))
    (hD₁:∀ P∈S,∀ v:F,‖v‖=1 → P v=0 →
      (k:ℝ)+δ<D₁ ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb))
    (Γ:Set ((∀ i,T i)→L[ℝ](∀ i,T i))) (hword:frames L d pad⊆Γ)
    (hclosed:∀ F∈closure Γ,Function.Bijective F → F∈Γ)
    (hΓ₀:∀ P F,F∈Γ → D₀ (P.comp F)=D₀ P) (hΓ₁:∀ P F,F∈Γ → D₁ (P.comp F)=D₁ P) :
    let μ:=addressLaw p
    let ξ:=μ.map (eval code)
    UniformGridInput ξ D₀ → UniformGridInput ξ D₁ →
    ∃ J:ℝ,0<J ∧ ∃ K:ℝ,1≤K ∧ log (3*K)≤J*gain/2 ∧ ∀ P∈S,
    ∀ (a M:ℝ) (_:0≤a) (_:exp a*exp J≤M)
      (N N' Nt:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i))
      (hN':∀ i x,a+J≤elapsed (d i) x (N' i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let W:=read d (fun _=>a) N hN pad
      let W':=read d (fun _=>a+J) N' hN' pad
      let Tm:=fun x=>emb (shift L b Nt pad (read d (fun _=>log M) Nt ht pad x))
      let cell:=fun x=>StoppedFloorCells.tag (M • P (Tm x))
      ∀ i:Words A N,let C:=W ⁻¹' {i}
        ∃ mark:Words A N'→Bool,
          μ.real (C∩{x|mark (W' x)=true})≤τ/2*μ.real C ∧
          (∀ c,μ.real (C∩{x|mark (W' x)=false ∧ ∃ z∈C,W' z=W' x ∧ cell z=c})≤K*exp (-(J*((k:ℝ)-ρ)))*μ.real C) ∧
          ∀ c (v:F),‖v‖=1 → P v=0 → ∀ t,μ.real (C∩{x|mark (W' x)=false ∧ ∃ z∈C,W' z=W' x ∧ cell z=c ∧
          |exp a*innerSL ℝ v (Tm z)-t|≤(exp J)⁻¹})≤K*exp (-(J*((k:ℝ)+δ)))*μ.real C := by
  classical
  intro μ ξ h₀ h₁
  let Ab:=fun P:F→L[ℝ]E k=>((EuclideanTailCap.supMap k).comp P).comp emb
  let Aj:=fun P:F→L[ℝ](Option (Fin k)→ℝ)=>P.comp emb
  let S₀:=Ab '' S
  let S₁:=Aj '' family S
  have hc₀:IsCompact S₀:=hS.image ((continuous_const.clm_comp continuous_id).clm_comp continuous_const)
  have hc₁:IsCompact S₁:=(PhysicalJointRows.compact S hS).image (continuous_id.clm_comp continuous_const)
  have hd₁:∀ Q∈S₁,(k:ℝ)+δ<D₁ Q := by
    rintro _ ⟨_,⟨⟨P,v⟩,hv,rfl⟩,rfl⟩
    exact hD₁ P hv.1.1 v (mem_sphere_zero_iff_norm.mp v.property) hv.2
  obtain ⟨g,hg,e,B₀,he,_,Gb⟩:=OriginalOrdinaryTest.ordinary p L b code hE rec d hL hmin hd hB hmax pad R hR hr
    S₀ hc₀ ((k:ℝ)-ρ) D₀ (by rintro _ ⟨P,hP,rfl⟩;exact hD₀ P hP) Γ hword hclosed hΓ₀ h₀
  obtain ⟨h,hh,f,B₁,hf,_,Gj⟩:=OriginalOrdinaryTest.ordinary p L b code hE rec d hL hmin hd hB hmax pad R hR hr
    S₁ hc₁ ((k:ℝ)+δ) D₁ hd₁ Γ hword hclosed hΓ₁ h₁
  let K:=max 1 (max (B₀ 1) (B₁ 1))
  have hk₀:B₀ 1≤K:=(le_max_left ..).trans (le_max_right ..)
  have hk₁:B₁ 1≤K:=(le_max_right ..).trans (le_max_right ..)
  obtain ⟨J,hJ,hsp,hcost⟩:=FewHistoryPower.step g h e f τ K gain hg hh hτ hgain
  refine ⟨J,hJ,K,le_max_left ..,hcost,?_⟩
  intro P hp a M ha hm N N' Nt hN hN' ht W W' Tm cell i C
  by_cases hc:0<μ.real C
  swap
  · have hz:μ.real C=0:=le_antisymm (not_lt.mp hc) measureReal_nonneg
    have zero (H:Set (Addr A)) (r:ℝ):μ.real (C∩H)≤r*μ.real C:=by rw [hz,mul_zero,←hz];exact measureReal_mono Set.inter_subset_left
    exact ⟨fun _=>false,zero _ _,fun _=>zero _ _,fun _ _ _ _ _=>zero _ _⟩
  obtain ⟨z,hz⟩:Set.Nonempty C:=by by_contra! H;rw [H,measureReal_empty] at hc;exact lt_irrefl _ hc
  have eq:W z=i:=hz
  have hpos:0<μ.real (W ⁻¹' {W z}):=by rw [eq];exact hc
  obtain ⟨mb,hmb,hb⟩:=Gb a J M ha hJ.le hm N N' Nt hN hN' ht z hpos
  obtain ⟨mj,hmj,hj⟩:=Gj a J M ha hJ.le hm N N' Nt hN hN' ht z hpos
  have hb' (y:Fin k→ℝ):=hb 1 (Ab P) ⟨P,hp,rfl⟩ y
  have hj' (v:F) (hv:‖v‖=1) (hv₀:P v=0) (y:Option (Fin k)→ℝ):=
    hj 1 _ ⟨_,⟨(P,⟨v,mem_sphere_zero_iff_norm.mpr hv⟩),⟨⟨hp,mem_univ _⟩,hv₀⟩,rfl⟩,rfl⟩ y
  have H:=TwoObservationMarks.node μ C W' Tm P cell id (exp a) (exp J) M (exp_pos _) (exp_pos _) hm
    (fun _=>rfl) mb mj _ _ _ _ (by simpa only [C,←eq] using hmb) (by simpa only [C,←eq] using hmj)
    (by intro y; simpa only [C,←eq] using hb' y) (by intro v hv hv₀ y;simpa only [C,←eq] using hj' v hv hv₀ y)
  refine ⟨fun j=>mb j || mj j,H.1.trans (mul_le_mul_of_nonneg_right hsp measureReal_nonneg),?_,?_⟩
  · intro c;apply (H.2.1 c).trans
    rw [show -((k:ℝ)-ρ)*J=-(J*((k:ℝ)-ρ)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₀ (exp_pos _).le) measureReal_nonneg
  · intro c v hv hv₀ t;apply (H.2.2 c v hv hv₀ t).trans
    rw [show -((k:ℝ)+δ)*J=-(J*((k:ℝ)+δ)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁ (exp_pos _).le) measureReal_nonneg
#print axioms rows
end ConditionalPowers.OriginalPairedRows
