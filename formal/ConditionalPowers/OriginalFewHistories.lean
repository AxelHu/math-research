import ConditionalPowers.OriginalPairedRows
import ConditionalPowers.TrueStopHorizon
import ConditionalPowers.FewTerminalSlabs
import ConditionalPowers.OriginalCellCount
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
namespace ConditionalPowers.OriginalFewHistories
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open PhysicalJointRows

open TrueStopHorizon HistoryConcentration

/-- Original Lemma 3.2. For the ordinary stopped distribution discard
whole terminal words according to the paths' *own* projected cell. The
actual doubly conditioned, pre-deletion law defines deficiency. All
unit rows of the orthogonal kernel and all slab centers are tested. The
power and its prefactor are uniform on the original compact family. -/
theorem few (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (S:Set (F→L[ℝ]E k)) (hS:IsCompact S)
    (ρ δ τ γ:ℝ) (hρ:0≤ρ) (hδ:0<δ) (hτ:0<τ) (hγ:0<γ)
    (hγτ:τ≤γ/8) (hρ':ρ≤γ/4*δ/8) (hτ':(k:ℝ)*τ≤γ/4*δ/8)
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
    ∃ J:ℝ,0<J ∧ ∃ c:ℝ,0<c ∧ ∃ C₀:ℝ,0≤C₀ ∧ ∀ P∈S,∀ M:ℝ,1≤M →
      ∀ (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let N:=⌊log M/J⌋₊
      let Tm:=read d (fun _=>log M) Nt ht pad
      let Z:=fun x=>emb (shift L b Nt pad (Tm x))
      let cell:=fun x=>StoppedFloorCells.tag (M • P (Z x))
      let W:=fun n=>read d (fun _=>time J n) (fun _=>⌈time J n/bmin⌉₊) (PhysicalSimilarityCriterion.horizon hmin d hd (time J n)) pad
      let θ:=fun x n=>ProbabilityTheory.cond (ProbabilityTheory.cond μ (cell ⁻¹' {cell x})) (W n ⁻¹' {W n x})
      let dirs:Type _ :={v:F // ‖v‖=1 ∧ P v=0}×ℝ
      let deficient:=fun x n=>∃ v:dirs,(3/4:ℝ)<(θ x n).real {y| |exp (time J n)*innerSL ℝ v.1.val (Z y)-v.2|≤(exp J)⁻¹}
      ∃ bad:Finset (Words A Nt),(∀ x,Tm x∈bad ↔ γ*N≤∑ n∈range N,bit (decide (deficient x n))) ∧
        μ.real (Tm ⁻¹' (bad:Set _))≤C₀*M^(-c) := by
  classical
  intro μ ξ h₀ h₁
  let gain:=3*(γ/4)*δ/4
  have hgain:0<gain:=by dsimp [gain];positivity
  obtain ⟨J,hJ,K,hK,hcost,HR⟩:=OriginalPairedRows.rows p L b code hE rec d hL hmin hd hB hmax
    pad R hR hr emb S hS ρ δ τ gain hτ hgain D₀ D₁ hD₀ hD₁ Γ hword hclosed hΓ₀ hΓ₁ h₀ h₁
  let a₀:=log 2*τ-τ/2
  let a₁:=(log 2/2-log (1+(1:ℝ)/4*(exp (log 2)-1)))*γ
  have ha₀:0<a₀:=by
    dsimp [a₀]
    have hlog:(1:ℝ)/2<log 2:=by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_pos (sub_pos.mpr hlog) hτ]
  have ha₁:0<a₁:=mul_pos deficient_log_margin hγ
  obtain ⟨Kp,hKp,hOp⟩:=(hS.image (show Continuous (fun P:F→L[ℝ]E k=>P.comp emb) from continuous_id.clm_comp continuous_const)).isBounded.exists_pos_norm_le
  let Lc:ℝ:=(2*(Kp*(2*R))+3)^k
  obtain ⟨c,hc,C₀,hC₀,Hpow⟩:=FewHistoryPower.physical J k K Lc gain a₀ a₁ hJ (Nat.cast_nonneg _)
    (zero_lt_one.trans_le hK) (by dsimp [Lc];positivity) hgain ha₀ ha₁ hcost
  refine ⟨J,hJ,c,hc,C₀,hC₀,?_⟩
  intro P hp M hM Nt ht N Tm Z raw W θ dirs deficient
  let NH:=fun n (_:I)=>⌈time J n/bmin⌉₊
  let hH:=fun n=>PhysicalSimilarityCriterion.horizon hmin d hd (time J n)
  have hw (n:ℕ):Measurable (W n):=measurable_read _ _ _ _ _
  have ht₀ (n:ℕ):0≤time J n:=by rw [time_eq];positivity
  have Hscale:=TrueStopHorizon.scale J M hJ hM
  obtain ⟨par,href,_⟩:=RealStopTree.ordinary d (fun n _=>time J n) (fun n _=>le_add_of_nonneg_right hJ.le)
    NH hH pad
  obtain ⟨I₀,hI₀,hcard⟩:=OriginalCellCount.cells L b code rec d hL M hM Nt ht pad R hR hr (P.comp emb) Kp hKp.le (hOp _ ⟨P,hp,rfl⟩)
  let cell:Addr A→I₀:=fun x=>⟨raw x,hI₀ x⟩
  have hTm:Measurable Tm:=measurable_read _ _ _ _ _
  letI : MeasurableSpace F:=borel F
  letI : BorelSpace F:=⟨rfl⟩
  have hZ:Measurable Z:=(measurable_of_finite (fun v=>emb (shift L b Nt pad v))).comp hTm
  have hcell:Measurable cell:=(show Measurable raw from
    (measurable_of_finite (fun v=>StoppedFloorCells.tag (M • P (emb (shift L b Nt pad v))))).comp hTm).subtype_mk
  let Sl:=fun (n:ℕ) (v:dirs)=>{x:Addr A| |exp (time J n)*innerSL ℝ v.1.val (Z x)-v.2|≤(exp J)⁻¹}
  have hSl:∀ n v,MeasurableSet (Sl n v):=fun n v=>measurableSet_le ((measurable_const.mul ((innerSL ℝ v.1.val).continuous.measurable.comp hZ)).sub measurable_const).abs measurable_const
  let μrow:=fun (n:ℕ) (i:Words A (NH n))=>μ.real (W n ⁻¹' {i})
  have row (n:ℕ) (i:Words A (NH n)):∃ mark:Words A (NH (n+1))→Bool, n<N →
      μ.real ((W n ⁻¹' {i})∩{x|mark (W (n+1) x)=true})≤τ/2*μrow n i ∧
      (∀ t:I₀,μ.real ((W n ⁻¹' {i})∩{x|mark (W (n+1) x)=false ∧ ∃ z,W n z=i ∧ W (n+1) z=W (n+1) x ∧ cell z=t})≤K*exp (-(J*((k:ℝ)-ρ)))*μrow n i) ∧
      ∀ (t:I₀) (v:dirs),μ.real ((W n ⁻¹' {i})∩{x|mark (W (n+1) x)=false ∧ ∃ z,W n z=i ∧ W (n+1) z=W (n+1) x ∧ cell z=t ∧ z∈Sl n v})≤K*exp (-(J*((k:ℝ)+δ)))*μrow n i := by
    by_cases hn:n<N
    swap
    · exact ⟨fun _=>false,fun h=>False.elim (hn h)⟩
    obtain ⟨mark,hm,hb,hj⟩:=HR P hp (time J n) M (ht₀ n) (Hscale.2 n hn) (NH n) (NH (n+1)) Nt (hH n) (hH (n+1)) ht i
    refine ⟨mark,fun _=>⟨hm,?_,?_⟩⟩
    · intro t;refine (measureReal_mono (μ:=μ) ?_ (measure_ne_top _ _)).trans (hb t.val)
      rintro x ⟨hx,hm,z,hz,he,hz'⟩;exact ⟨hx,hm,z,hz,he,congrArg Subtype.val hz'⟩
    · intro t v;refine (measureReal_mono (μ:=μ) ?_ (measure_ne_top _ _)).trans (hj t.val v.1.val v.1.property.1 v.1.property.2 v.2)
      rintro x ⟨hx,hm,z,hz,he,hz',hs⟩;exact ⟨hx,hm,z,hz,he,congrArg Subtype.val hz',hs⟩
  choose mark hrow using row
  have Hfew:=FewTerminalSlabs.few μ W hw par href cell hcell mark Sl hSl N J k ρ δ γ τ (τ/2) K
    hJ.le (Nat.cast_nonneg _) hρ hδ.le hγ.le hγτ hρ' hτ' hK (fun n hn i=>(hrow n i hn).1)
    (fun t n hn i=>(hrow n i hn).2.1 t) (fun t n hn i v=>(hrow n i hn).2.2 t v)
  have hset (x:Addr A):cell ⁻¹' {cell x}=raw ⁻¹' {raw x}:=by ext z;change cell z=cell x ↔ raw z=raw x;exact Subtype.ext_iff
  simp only [hset] at Hfew
  have hcount:(Fintype.card I₀:ℝ)≤Lc*M^(k:ℝ):=by simpa only [Fintype.card_coe,Real.rpow_natCast] using hcard
  have hpow:=Hpow M hM N _ Hscale.1 hcount
  simp only [a₀,a₁,gain,neg_mul] at hpow Hfew
  have Htot:=Hfew.trans hpow
  let act:=fun v n i=>decide (∃ r:dirs,(3/4:ℝ)<(ProbabilityTheory.cond (ProbabilityTheory.cond μ (raw ⁻¹' {v})) (W n ⁻¹' {i})).real (Sl n r))
  have early (n:ℕ) (hn:n<N):time J n≤log M:=by
    have e:=Hscale.2 n hn
    rw [←exp_add,←exp_log (zero_lt_one.trans_le hM),exp_le_exp] at e
    linarith
  obtain ⟨bad,hbad⟩:=TrueStopHorizon.whole W Tm raw N (fun n hn=>by
    obtain ⟨f,hf⟩:=TransferStops.factors d (fun _=>time J n) (fun _=>log M) (fun _=>early n hn) (NH n) Nt (hH n) ht pad
    intro x y e;exact (hf x).symm.trans ((congrArg f e).trans (hf y))) (fun x y e=>congrArg (fun w=>StoppedFloorCells.tag (M • P (emb (shift L b Nt pad w)))) e) act (γ*N)
  refine ⟨bad,hbad,?_⟩
  have eq:Tm ⁻¹' (bad:Set _)={x|γ*N≤∑ n∈range N,bit (act (raw x) n (W n x))}:=Set.ext hbad
  rw [eq];exact Htot
#print axioms few
end ConditionalPowers.OriginalFewHistories
