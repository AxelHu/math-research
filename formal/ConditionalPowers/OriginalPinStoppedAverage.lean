import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinFirstStop
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Real Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalPinStoppedAverage
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
/-- Average over the original restricted parameter measure. It suffices
to test every true centered affine stopped pin map against its restricted
fresh law, with weight counted once even when coded images overlap. -/
theorem average (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i l x,‖L i l x‖=exp (-d i l)*‖x‖) (pad:∀ i,A i)
    {D R:ℝ} (hD:0≤D) (hd:∀ i l,d i l≤D) (hr:∀ x,‖RealStopGeometry.eval code x‖≤R)
    (U:Set (∀ i,T i)) (mU:MeasurableSet U) (M:ℝ) (hM:1≤M) (N:I→ℕ) (hN:∀ i z,log M≤elapsed (d i) z (N i)):
    let μ:=addressLaw p
    let ξ:=μ.map (RealStopGeometry.eval code)
    ∀ (cost:(∀ i,T i)→ℝ≥0∞),Measurable cost → ∀ H:ℝ≥0∞,
    (∀ (x₀ a:∀ i,T i),‖x₀‖≤R → a∈U → ∀ B:(∀ i,T i)≃L[ℝ](∀ i,T i),‖B.toContinuousLinearMap‖≤1 →
      ‖B.symm.toContinuousLinearMap‖≤exp D → (∀ᵐ x ∂ξ,‖B (x-x₀)‖<2*R+1) →
      let read':=fun x=>a+M⁻¹ • B (x-x₀)
      (∫⁻ x,cost (read' x) ∂ξ.restrict (read' ⁻¹' U))≤H) →
    (∫⁻ a,cost a ∂ξ.restrict U)≤H:=by
  classical
  intro μ ξ cost meas H loc
  let W:=read d (fun _=>log M) N hN pad
  let w:=fun j=>μ.real (W ⁻¹' {j})
  let F:=fun j (x:∀ i,T i)=>shift L b N pad j+M⁻¹ • op L M N pad j x
  let τ:=fun j=>ξ.restrict (F j ⁻¹' U)
  obtain ⟨hp,total,dec,data⟩:=OriginalPinFirstStop.decompose p L b code mc rec d hL pad hD hd hr U mU M hM N hN
  change ξ.restrict U=∑ j,ENNReal.ofReal (w j) • (τ j).map (F j) at dec
  rw [dec,lintegral_finset_sum_measure]
  calc
    _≤∑ j,ENNReal.ofReal (w j)*H:=by
      apply Finset.sum_le_sum;intro j _
      rw [lintegral_smul_measure,smul_eq_mul]
      by_cases pw:0<w j
      · by_cases nz:τ j=0
        · simp [nz]
        · apply mul_le_mul_right _ _
          obtain ⟨x₀,xrad,inU,B,nb,ib,id',support⟩:=data j pw nz
          change ∀ x,F j x=F j x₀+M⁻¹ • B (x-x₀) at id'
          let Φ:=fun x=>F j x₀+M⁻¹ • B (x-x₀)
          have eq:F j=Φ:=funext id'
          have mF:Measurable (F j):=(continuous_const.add (continuous_const.smul (op L M N pad j).continuous)).measurable
          rw [lintegral_map meas mF];dsimp only [τ];rw [eq]
          exact loc x₀ (F j x₀) xrad inU B nb ib support
      · have zw:w j=0:=le_antisymm (le_of_not_gt pw) (hp j)
        simp [zw]
    _=H:=by rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=>hp j),total,ENNReal.ofReal_one,one_mul]
#print axioms average
end ConditionalPowers.OriginalPinStoppedAverage
