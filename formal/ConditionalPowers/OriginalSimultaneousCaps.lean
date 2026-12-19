import ConditionalPowers.DimensionSourceCap
import ConditionalPowers.InvertibleFrames
import ConditionalPowers.ActualPastLaw
import ConditionalPowers.AllRadiusChildren
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 850000
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.OriginalSimultaneousCaps
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- Manuscript Lemma 2.1 with its two cited setup inputs explicitly
exposed: dimension invariance on the compact frame closure and uniform
unconditional projection entropy for a compact strict family. Every
positive past uses the *actual conditional law*. One deletion of whole
children works for all maps, all radius factors, and all continuations. -/
theorem after_every_past (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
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
    ∃ γ:ℝ,0<γ ∧ ∃ Cdel:ℝ,∃ Cball:ℝ→ℝ,0≤Cdel ∧ (∀ ρ,0≤Cball ρ) ∧
    ∀ (a:ℝ) (_:0≤a) (N:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i)) (z:Addr A),
      let W₀:=read d (fun _=>a) N hN pad
      let C₀:=W₀ ⁻¹' {W₀ z}
      let k:=fun i=>(W₀ z i).1.val
      let r:=fun i=>elapsed (d i) (z i) (k i)-a
      let F:=op L (exp a) N pad (W₀ z)
      0<μ.real C₀ → ∀ (j:ℝ) (_:0≤j) (N₁:I→ℕ) (hN₁:∀ i x,j-r i≤elapsed (d i) x (N₁ i)),
        let W₁:=read d (fun i=>j-r i) N₁ hN₁ pad
        let child:=W₁ ∘ ActualPastLaw.tail k
        let ν:=ProbabilityTheory.cond μ C₀
        ∃ bad:Finset (Words A N₁), ν.real (child ⁻¹' (bad:Set _))≤Cdel*exp (-γ*j) ∧
          ∀ (ρ:ℝ) (P) (_:P∈D) (y:J→ℝ) (hit:Finset (Words A N₁)),
            (∀ w∈hit,w∉bad ∧ (‖P (F (shift L b N₁ pad w))-y‖≤ρ*exp (-j) ∨
              ∃ x:Addr A,W₁ x=w ∧ ‖P (F (eval code x))-y‖≤ρ*exp (-j))) →
            ν.real (child ⁻¹' (hit:Set _))≤Cball ρ*exp (-s*j) := by
  classical
  intro μ ξ hGrid
  by_cases hs:0≤s
  swap
  · refine ⟨1,zero_lt_one,0,fun _=>1,le_rfl,fun _=>zero_le_one,?_⟩
    intro a ha N hN z W₀ C₀ k r F hpos j hj N₁ hN₁ W₁ child ν
    have hne : μ C₀≠0 := fun he=>by simp only [measureReal_def,he,ENNReal.toReal_zero,lt_self_iff_false] at hpos
    letI : IsProbabilityMeasure ν:=ProbabilityTheory.cond_isProbabilityMeasure hne
    refine ⟨∅,by simp,?_⟩
    intro ρ P hP y hit _
    have hh:ν.real (child ⁻¹' (hit:Set _))≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact hh.trans (by rw [one_mul];exact one_le_exp (mul_nonneg (by linarith) hj))
  let C:=closure (frames L d pad)
  have hCG:C⊆Γ := InvertibleFrames.closure_in_group L d pad hL hB hmax Γ hword hclosed
  have hinv : ∀ P F,F∈C → dim (P.comp F)=dim P := fun P F hF=>hΓ P F (hCG hF)
  let A₀:=compose D C
  have hA:IsCompact A₀:=CompactFrameProducts.compact D C hD (NormalizedWordOperator.compact L d pad hL)
  obtain ⟨KP,hKP,hOp⟩:=hA.isBounded.exists_pos_norm_le
  obtain ⟨γ,hγ,Cd,Cb,hCd,hCb,H⟩:=from_dimension p L b code hE rec d hL hmin hd pad R hR hr
    A₀ hA s 1 hs dim (test dim D C hDim hinv) hinv hGrid
  let Aρ:=fun ρ:ℝ=>2*(ScaledBallCover.count (Y:=J→ℝ) (ρ+2*KP*(exp B*R)):ℝ)*Cb
  refine ⟨γ,hγ,2*Cd,Aρ,by positivity,fun ρ=>by dsimp [Aρ];positivity,?_⟩
  intro a ha N hN z W₀ C₀ k r F hpos j hj N₁ hN₁ W₁ child ν
  have hf:F∈C := by
    apply subset_closure
    refine ⟨exp a,one_le_exp ha,N,by simpa only [log_exp] using hN,z,?_⟩
    have same (v:ℝ) (e:v=a) (hv:∀ i x,v≤elapsed (d i) x (N i)) : read d (fun _=>v) N hv pad z=W₀ z := by subst v;rfl
    exact congrArg (op L (exp a) N pad) (same _ (log_exp a) _).symm
  have hres (i:I) : r i≤B := (residual d ha hB hmax N hN z i).2
  obtain ⟨bad,hbad,hTest⟩:=AllRadiusChildren.simultaneous p L b code hE rec d hL pad R hR hr
    B KP s γ Cd Cb j r hres N₁ hN₁ A₀ hOp (H (exp j) (one_le_exp hj))
  have hh (S:Finset (Words A N₁)) : ν.real (child ⁻¹' (S:Set _))=μ.real (W₁ ⁻¹' (S:Set _)) :=
    ActualPastLaw.conditional p d (fun _=>a) N hN pad z hpos _ ((measurable_read _ _ _ _ _) S.measurableSet)
  refine ⟨bad,(hh bad).le.trans hbad,?_⟩
  intro ρ P hP y hit hhit
  rw [hh]
  apply hTest ρ (P.comp F) (mem hP hf) y hit
  intro w hw
  refine ⟨(hhit w hw).1,?_⟩
  rcases (hhit w hw).2 with ht|⟨x,hx,ht⟩
  · exact ⟨shift L b N₁ pad w,by simpa only [sub_self,norm_zero] using (show 0≤exp B*R*exp (-j) by positivity),ht⟩
  · refine ⟨eval code x,?_,ht⟩
    rw [←hx]
    exact DelayedChildGeometry.distance L b code rec d hL j B r hres N₁ hN₁ pad R hR hr x
#print axioms after_every_past
end ConditionalPowers.OriginalSimultaneousCaps
