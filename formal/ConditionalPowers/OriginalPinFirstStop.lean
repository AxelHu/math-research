import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Real Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalPinFirstStop
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
/-- Restrict the *original* pin-product measure to its parameter patch
after taking the true first stop at log M. Every surviving positive
word comes from a restricted copy of the unrestricted pin law, has an
anchor inside the patch, and has a uniformly invertible rescaled frame. -/
theorem decompose (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i l x,‖L i l x‖=exp (-d i l)*‖x‖) (pad:∀ i,A i)
    {D R:ℝ} (hD:0≤D) (hd:∀ i l,d i l≤D) (hr:∀ x,‖RealStopGeometry.eval code x‖≤R)
    (U:Set (∀ i,T i)) (mU:MeasurableSet U) (M:ℝ) (hM:1≤M) (N:I→ℕ) (hN:∀ i z,log M≤elapsed (d i) z (N i)):
    let μ:=addressLaw p
    let ξ:=μ.map (RealStopGeometry.eval code)
    let W:=read d (fun _=>log M) N hN pad
    let w:=fun j=>μ.real (W ⁻¹' {j})
    let F:=fun j (x:∀ i,T i)=>shift L b N pad j+M⁻¹ • op L M N pad j x
    let τ:=fun j=>ξ.restrict (F j ⁻¹' U)
    (∀ j,0≤w j) ∧ ∑ j,w j=1 ∧ ξ.restrict U=∑ j,ENNReal.ofReal (w j) • (τ j).map (F j) ∧
    ∀ j,0<w j → τ j≠0 → ∃ (x₀:∀ i,T i),‖x₀‖≤R ∧ F j x₀∈U ∧
      ∃ B:(∀ i,T i)≃L[ℝ](∀ i,T i),‖B.toContinuousLinearMap‖≤1 ∧ ‖B.symm.toContinuousLinearMap‖≤exp D ∧
      (∀ x,F j x=F j x₀+M⁻¹ • B (x-x₀)) ∧ ∀ᵐ x ∂ξ,‖B (x-x₀)‖<2*R+1:=by
  classical
  intro μ ξ W w F τ
  have ce:Measurable (RealStopGeometry.eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  have prob:IsProbabilityMeasure ξ:=Measure.isProbabilityMeasure_map ce.aemeasurable
  have mF (j:Words A N):Measurable (F j):=(continuous_const.add (continuous_const.smul (op L M N pad j).continuous)).measurable
  obtain ⟨pos,sum,law⟩:=mixture_law p L b code mc rec d M (zero_lt_one.trans_le hM) N hN pad id measurable_id
  rw [Measure.map_id] at law
  change ξ=∑ j,ENNReal.ofReal (w j) • ξ.map (F j) at law
  have r:∀ᵐ x ∂ξ,‖x‖≤R:= (ae_map_iff ce.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ hr)
  refine ⟨pos,sum,?_,?_⟩
  · calc
      ξ.restrict U=(Measure.restrictₗ U) (∑ j,ENNReal.ofReal (w j) • ξ.map (F j)):=congrArg (fun κ=>κ.restrict U) law
      _=∑ j,ENNReal.ofReal (w j) • (τ j).map (F j):=by rw [map_sum];apply Finset.sum_congr rfl;intro j _;rw [map_smul];exact congrArg (fun η=>ENNReal.ofReal (w j) • η) (Measure.restrict_map (mF j) mU)
  · intro j pj nz
    have ne:(W ⁻¹' {j}).Nonempty:=by
      by_contra! h;change 0<μ.real (W ⁻¹' {j}) at pj;rw [h,measureReal_empty] at pj;exact lt_irrefl _ pj
    obtain ⟨z,iz⟩:=ne
    have zj:W z=j:=iz
    let C:=op L M N pad j
    have mem:C∈frames L d pad:=⟨M,hM,N,hN,z,congrArg (op L M N pad) zj.symm⟩
    let B:= (LinearEquiv.ofBijective C.toLinearMap (InvertibleFrames.bijective L d pad hL hD hd C (subset_closure mem))).toContinuousLinearEquiv
    have norm:‖B.toContinuousLinearMap‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using bounded L d pad hL mem
    have inv:‖B.symm.toContinuousLinearMap‖≤exp D:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le;intro x
      have h:=InvertibleFrames.lower L d pad hL hD hd C (subset_closure mem) (B.symm x)
      change ‖B.symm x‖≤exp D*‖B (B.symm x)‖ at h;simpa only [B.apply_symm_apply] using h
    haveI:NeZero (τ j):=⟨nz⟩
    have exists':∀ᵐ x ∂τ j,‖x‖≤R ∧ F j x∈U:=(ae_restrict_of_ae r).and (ae_restrict_mem (mU.preimage (mF j)))
    obtain ⟨x₀,hx,hu⟩:=exists'.exists
    refine ⟨x₀,hx,hu,B,norm,inv,?_,?_⟩
    · intro x;change shift L b N pad j+M⁻¹ • C x=shift L b N pad j+M⁻¹ • C x₀+M⁻¹ • C (x-x₀)
      rw [map_sub,smul_sub];abel
    · filter_upwards [r] with x h
      have l:‖B (x-x₀)‖≤‖x-x₀‖:=(B.toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm (norm_nonneg _)).trans_eq (one_mul _))
      linarith [norm_sub_le x x₀]
#print axioms decompose
end ConditionalPowers.OriginalPinFirstStop
