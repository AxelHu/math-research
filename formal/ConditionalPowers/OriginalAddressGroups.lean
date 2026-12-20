import ConditionalPowers.RealStopGeometry
import ConditionalPowers.BernoulliPrepend
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalAddressGroups
open BernoulliPrepend TransferStops
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSpace (T i)]
/-- The interleaved time-by-factor Bernoulli law used by the stopping theory is exactly the independent family of original factor addresses. -/
theorem addresses (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]:
    addressLaw p=Measure.pi (fun i=>Measure.infinitePi (fun _:ℕ=>p i)):=by
  let e:=Equiv.sigmaEquivProd I ℕ
  let M:=MeasurableEquiv.piCongrLeft (fun q:I×ℕ=>A q.1) e
  have law:(Measure.infinitePi (fun q:Sigma (fun _:I=>ℕ)=>p q.1)).map M=Measure.infinitePi (fun q:I×ℕ=>p q.1):=
    Measure.infinitePi_map_piCongrLeft (fun q:I×ℕ=>p q.1) e
  have eq:(BernoulliPrepend.curry (A:=A)) ∘ M=MeasurableEquiv.piCurry (fun i (_:ℕ)=>A i):=by
    funext x i n
    rfl
  let μ:=Measure.infinitePi (fun q:Sigma (fun _:I=>ℕ)=>p q.1)
  rw [addressLaw,←law]
  calc
    (μ.map M).map BernoulliPrepend.curry=μ.map (BernoulliPrepend.curry ∘ M):=
      Measure.map_map (μ:=μ) (BernoulliPrepend.measurable_curry (A:=A)) M.measurable
    _ = _:=by rw [eq];exact (Measure.infinitePi_map_piCurry (fun i (_:ℕ)=>p i)).trans (Measure.infinitePi_eq_pi _)
theorem physical (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (code:∀ i,(ℕ→A i)→T i)
    (hm:∀ i,Measurable (code i)):
    (addressLaw p).map (fun z i=>code i (z i))=Measure.pi (fun i=>(Measure.infinitePi (fun _:ℕ=>p i)).map (code i)):=by
  letI : ∀ i,IsProbabilityMeasure ((Measure.infinitePi (fun _:ℕ=>p i)).map (code i)):=fun i=>Measure.isProbabilityMeasure_map (hm i).aemeasurable
  rw [addresses];exact Measure.pi_map_pi fun i=>(hm i).aemeasurable
#print axioms addresses
#print axioms physical
end ConditionalPowers.OriginalAddressGroups
