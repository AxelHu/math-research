import ConditionalPowers.OriginalTangentNull
import ConditionalPowers.PinSlabAddress
import ConditionalPowers.PinProductSlabs
import Mathlib.Tactic
noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ENNReal
namespace ConditionalPowers.OriginalStoppedTangents
open BernoulliPrepend TransferStops StoppedAffineProduct RealStopGeometry NormalizedWordOperator StoppedDoubleDeletion OriginalPulledCone
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
/-- The geometric testing principle is automatic for the genuine stopped product law. Zero-weight words need no invertibility claim. -/
theorem fine (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {m B : ℝ} (hmin : 0 < m) (hd : ∀ i a, m ≤ d i a)
    (hB : 0 ≤ B) (hmax : ∀ i a, d i a ≤ B)
    (pad : ∀ i, A i) (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖RealStopGeometry.eval code x‖ ≤ R) :
    OriginalTangentNull.Fine ((addressLaw p).map (RealStopGeometry.eval code)) R (exp B):=by
  classical
  let μ:=(addressLaw p).map (RealStopGeometry.eval code)
  have hcode : Measurable (RealStopGeometry.eval code) := measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map hcode.aemeasurable
  have car:∀ᵐ x ∂μ,x∈closedBall 0 R:=(ae_map_iff hcode.aemeasurable isClosed_closedBall.measurableSet).mpr
    (ae_of_all _ fun x=>by simpa only [mem_closedBall,dist_zero_right] using hr x)
  intro τ hτ
  let M:=max 1 (τ⁻¹+1)
  have M1:1≤M:=le_max_left _ _
  have Mp:0<M:=zero_lt_one.trans_le M1
  have Mi:τ⁻¹<M:=lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨M⁻¹,inv_pos.mpr Mp,(inv_lt_comm₀ Mp hτ).mpr Mi,?_⟩
  intro K cp bound test
  by_cases top:bound=⊤
  · simp [top]
  let N:I→ℕ:=fun _=>⌈log M/m⌉₊
  have hN:∀ i x,log M≤OrdinaryStop.elapsed (d i) x (N i):=PhysicalSimilarityCriterion.horizon hmin d hd _
  let W:=read d (fun _=>log M) N hN pad
  let pw:=fun w=>(addressLaw p).real (W ⁻¹' {w})
  let C:=op L M N pad
  let v:=shift L b N pad
  let F:=fun w=>affine (v w) M⁻¹ (C w)
  have hf:∀ w,Measurable (F w):=fun w=>(continuous_const.add ((C w).continuous.const_smul M⁻¹)).measurable
  obtain ⟨hpn,hps,mix⟩:=mixture_law p L b code hm rec d M Mp N hN pad id measurable_id
  rw [Measure.map_id] at mix
  have mass:=PinSlab.mixture_real μ pw hpn F hf mix cp.isClosed.measurableSet
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) top).mp
  change μ.real K≤_
  rw [mass]
  calc
    ∑ w,pw w*μ.real (F w ⁻¹' K) ≤∑ w,pw w*bound.toReal:=by
      apply Finset.sum_le_sum;intro w _
      by_cases pos:0<pw w
      · have live:(W ⁻¹' {w}).Nonempty:=by
          by_contra bad;change 0<(addressLaw p).real (W ⁻¹' {w}) at pos
          rw [not_nonempty_iff_eq_empty.mp bad,measureReal_empty] at pos;exact lt_irrefl _ pos
        obtain ⟨z,hz⟩:=live
        have member:C w∈frames L d pad:=⟨M,M1,N,hN,z,congrArg C (show W z=w from hz).symm⟩
        have cn:‖C w‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using bounded L d pad hL member
        have est:=test (v w) (C w) cn (InvertibleFrames.bijective L d pad hL hB hmax _ (subset_closure member)).2
          (InvertibleFrames.lower L d pad hL hB hmax _ (subset_closure member))
        have eq:μ (F w ⁻¹' K)=μ ((F w ⁻¹' K)∩closedBall 0 R):=by
          apply measure_congr;filter_upwards [car] with x hx;apply propext;exact ⟨fun y=>⟨y,hx⟩,And.left⟩
        change μ ((F w ⁻¹' K)∩closedBall 0 R)≤_ at est
        apply mul_le_mul_of_nonneg_left _ pos.le
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) top).mpr (eq.trans_le est)
      · simp [le_antisymm (le_of_not_gt pos) (hpn w)]
    _ = _:=by rw [←Finset.sum_mul,show ∑ w,pw w=1 from hps,one_mul]
#print axioms fine
end ConditionalPowers.OriginalStoppedTangents
