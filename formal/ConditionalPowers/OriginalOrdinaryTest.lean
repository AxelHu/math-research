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
namespace ConditionalPowers.OriginalOrdinaryTest
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- Uniform geometric rows on genuine ordinary children. Membership
means some address through that child has a terminal translation in
the physical ball, not that an arbitrarily chosen representative does.
Marks and constants are chosen before the tested map and center. -/
theorem ordinary (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (D : Set ((∀ i,T i)→L[ℝ](J→ℝ))) (hD : IsCompact D) (s:ℝ)
    (dim:((∀ i,T i)→L[ℝ](J→ℝ))→ℝ) (hDim:∀ P∈D,s<dim P)
    (Γ:Set ((∀ i,T i)→L[ℝ](∀ i,T i))) (hword:frames L d pad⊆Γ)
    (hclosed:∀ F∈closure Γ,Function.Bijective F → F∈Γ)
    (hΓ:∀ P F,F∈Γ → dim (P.comp F)=dim P) :
    let μ:=addressLaw p
    let ξ:=μ.map (eval code)
    UniformGridInput ξ dim →
    ∃ γ:ℝ,0<γ ∧ ∃ Cd:ℝ,∃ Cb:ℝ→ℝ,0≤Cd ∧ (∀ r,0≤Cb r) ∧
    ∀ (a j M:ℝ) (_:0≤a) (_:0≤j) (_:exp a*exp j≤M)
      (N K Nt:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i))
      (hK:∀ i x,a+j≤elapsed (d i) x (K i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i))
      (z:Addr A),
      let W:=read d (fun _=>a) N hN pad
      let W':=read d (fun _=>a+j) K hK pad
      let Tm:=fun x=>shift L b Nt pad (read d (fun _=>log M) Nt ht pad x)
      let C:=W ⁻¹' {W z}
      0<μ.real C → ∃ mark:Words A K→Bool,μ.real (C∩{x|mark (W' x)=true})≤Cd*exp (-γ*j)*μ.real C ∧
        ∀ r Q,Q∈D → ∀ y:J→ℝ, μ.real (C∩{x|mark (W' x)=false ∧ ∃ v∈C,W' v=W' x ∧
        ‖Q (Tm v)-y‖≤r/(exp a*exp j)})≤Cb r*exp (-s*j)*μ.real C := by
  classical
  intro μ ξ hGrid
  obtain ⟨γ,hγ,Cd,Cb,hCd,hCb,H⟩:=OriginalSimultaneousCaps.after_every_past p L b code hE rec d hL hmin hd hB hmax
    pad R hR hr D hD s dim hDim Γ hword hclosed hΓ hGrid
  obtain ⟨Kp,hKp,hOp⟩:=hD.isBounded.exists_pos_norm_le
  refine ⟨γ,hγ,Cd,fun r=>Cb (r+Kp*R),hCd,fun r=>hCb _,?_⟩
  intro a j M ha hj hm N K Nt hN hK ht z W W' Tm C hpos
  let k:=fun i=>(W z i).1.val
  let r₀:=fun i=>elapsed (d i) (z i) (k i)-a
  let N₁:=fun i=>⌈(j-r₀ i)/bmin⌉₊
  have hh : ∀ i x,j-r₀ i≤elapsed (d i) x (N₁ i):=fun i=>PhysicalSimilarityCriterion.horizon hmin d hd _ i
  let V:=read d (fun i=>j-r₀ i) N₁ hh pad
  let child:=V ∘ ActualPastLaw.tail k
  let F:=op L (exp a) N pad (W z)
  obtain ⟨bad,hbad,HH⟩:=H a ha N hN z hpos j hj N₁ hh
  obtain ⟨f,hf⟩:=RelativeChildRead.factors d a j hj N K hN hK pad z N₁ hh
  let cert:=fun (q:D×ℝ) (y:J→ℝ) (w:Words A N₁)=>∃ v:Addr A,V v=w ∧
    ‖q.1.val (F (eval code v))-exp a • (y-q.1.val (shift L b N pad (W z)))‖≤(q.2+Kp*R)*exp (-j)
  let test:=fun (q:D×ℝ) (y:J→ℝ) (x:Addr A)=>‖q.1.val (Tm x)-y‖≤q.2/(exp a*exp j)
  have hcert : ∀ q y x,x∈C → test q y x → cert q y (child x) := by
    intro q y x hx htest
    have he:W x=W z:=hx
    let P:=q.1.val
    have heN:∀ i v,log (exp a)≤elapsed (d i) v (N i):=by simpa only [log_exp] using hN
    have hphys:=TerminalParentTest.physical L b code rec d hL (exp a) (exp j) M (exp_pos _) (exp_pos _) hm N Nt heN ht pad R hR hr P y q.2 x htest
    have same (v:ℝ) (e:v=a) (hv:∀ i z,v≤elapsed (d i) z (N i)) : read d (fun _=>v) N hv pad x=W x := by subst v;rfl
    change ‖P (op L (exp a) N pad (read d (fun _=>log (exp a)) N heN pad x) (eval code (ActualPastLaw.tail (fun i=>(read d (fun _=>log (exp a)) N heN pad x i).1.val) x)))-exp a • (y-P (shift L b N pad (read d (fun _=>log (exp a)) N heN pad x)))‖≤_ at hphys
    rw [same _ (log_exp a) heN] at hphys
    change ‖P (op L (exp a) N pad (W x) (eval code (ActualPastLaw.tail (fun i=>(W x i).1.val) x)))-exp a • (y-P (shift L b N pad (W x)))‖≤_ at hphys
    rw [he] at hphys
    refine ⟨ActualPastLaw.tail k x,rfl,hphys.trans ?_⟩
    rw [div_eq_mul_inv,←exp_neg]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right (hOp _ q.1.property) hR) _) (exp_pos _).le
  have hcap : ∀ q y (S:Finset (Words A N₁)),(∀ w∈S,w∉bad ∧ cert q y w) →
       (ProbabilityTheory.cond μ C).real (child ⁻¹' (S:Set _))≤Cb (q.2+Kp*R)*exp (-s*j) := by
    intro q y S hs
    apply HH (q.2+Kp*R) q.1.val q.1.property (exp a • (y-q.1.val (shift L b N pad (W z)))) S
    exact fun w hw=>⟨(hs w hw).1,Or.inr (hs w hw).2⟩
  obtain ⟨mark,hmark,hbound⟩:=FeasibleOrdinaryChild.lift μ C ((measurable_read d (fun _=>a) N hN pad) (measurableSet_singleton _))
    W' child f hf bad _ hbad test (fun q _=>Cb (q.2+Kp*R)*exp (-s*j)) cert hcert hcap
  exact ⟨mark,hmark,fun r Q hQ y=>hbound (⟨Q,hQ⟩,r) y⟩
#print axioms ordinary
end ConditionalPowers.OriginalOrdinaryTest
