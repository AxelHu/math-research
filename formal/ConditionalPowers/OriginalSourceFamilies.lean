import ConditionalPowers.OriginalCanonicalNull
import ConditionalPowers.OriginalGroupedSources
import ConditionalPowers.OriginalPositiveDomain
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalSourceFamilies
open BernoulliPrepend TransferStops RealStopGeometry
/-- An original finite product source as used in the cited compact-image approximation. Each member of a sequence can have completely different factor alphabets and probabilities. All type classes below are the actual factor-space structures, not projection estimates. -/
structure Base (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  J:Type
  [finiteJ:Fintype J]
  [decJ:DecidableEq J]
  A:J→Type
  T:J→Type
  [fA:∀ j,Fintype (A j)]
  [mA:∀ j,MeasurableSpace (A j)]
  [singletonA:∀ j,MeasurableSingletonClass (A j)]
  [topA:∀ j,TopologicalSpace (A j)]
  [discA:∀ j,DiscreteTopology (A j)]
  [borelA:∀ j,BorelSpace (A j)]
  [neA:∀ j,Nonempty (A j)]
  [normT:∀ j,NormedAddCommGroup (T j)]
  [spaceT:∀ j,NormedSpace ℝ (T j)]
  [fdT:∀ j,FiniteDimensional ℝ (T j)]
  [mT:∀ j,MeasurableSpace (T j)]
  [borelT:∀ j,BorelSpace (T j)]
  [countT:∀ j,SecondCountableTopology (T j)]
  [standard:StandardBorelSpace (∀ j,T j)]
  [besi:HasBesicovitchCovering (∀ j,T j)]
  p:∀ j,Measure (A j)
  [pr:∀ j,IsProbabilityMeasure (p j)]
  positive:∀ j a,0<p j {a}
  L:∀ j,A j→T j→L[ℝ]T j
  b:∀ j,A j→T j
  E:∀ j,(ℕ→A j)→T j
  meas:∀ j,Measurable (E j)
  continuous:Continuous (eval E)
  recurse:∀ j z,E j z=b j (z 0)+L j (z 0) (E j (fun i=>z (i+1)))
  d:∀ j,A j→ℝ
  pad:∀ j,A j
  similar:∀ j a x,‖L j a x‖=exp (-d j a)*‖x‖
  lo:ℝ
  up:ℝ
  R:ℝ
  lo_pos:0<lo
  d_lo:∀ j a,lo≤d j a
  up_nonneg:0≤up
  d_up:∀ j a,d j a≤up
  R_nonneg:0≤R
  radius:∀ z,‖eval E z‖≤R
  span:∀ j,affineSpan ℝ (range (E j))=⊤
  e:(∀ j,T j)≃L[ℝ]F
attribute [instance] Base.finiteJ Base.decJ Base.fA Base.mA Base.singletonA Base.topA Base.discA Base.borelA Base.neA Base.normT Base.spaceT Base.fdT Base.mT Base.borelT Base.countT Base.standard Base.besi Base.pr
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
def Base.raw (B:Base F):Measure (∀ j,B.T j):=(addressLaw B.p).map (eval B.E)
instance (B:Base F):IsProbabilityMeasure B.raw:=Measure.isProbabilityMeasure_map B.continuous.measurable.aemeasurable
def Base.inSpace (B:Base F):Measure F:=B.raw.map B.e
instance (B:Base F):IsProbabilityMeasure B.inSpace:=Measure.isProbabilityMeasure_map B.e.continuous.measurable.aemeasurable
theorem Base.scalar (B:Base F):OriginalNullReadout.All B.inSpace:=by
  apply OriginalNullReadout.equiv _ B.e
  exact OriginalSourceNull.fromSpans B.p B.L B.b B.E B.meas B.recurse B.d B.lo_pos B.d_lo B.up_nonneg B.d_up B.pad B.similar B.radius B.positive B.span
#print axioms Base.scalar
end ConditionalPowers.OriginalSourceFamilies
