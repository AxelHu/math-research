import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinStoppedAverage
import ConditionalPowers.OriginalPinCompactBand
import ConditionalPowers.OriginalPinPhysicalSource
import ConditionalPowers.PinSlabAddress
import ConditionalPowers.OriginalPinStrictPinWindow
import ConditionalPowers.OriginalPinFrameOrbit
import ConditionalPowers.OriginalPinParameterTest
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Real Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPinOpenCellTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {Z F:Type*} [TopologicalSpace Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open PhysicalSimilarityCriterion FirstGoodCylinders
variable {J:Type*} [Fintype J] [DecidableEq J] {Ac Tc:J→Type*}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]
set_option maxHeartbeats 1000000 in
/-- First choose the true physical open neighborhood of the strict orbit; only then localize pin and centre rectangles. Full dimension is not imposed on nearby, possibly non-strict matrices. -/
theorem local_test {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)]:
    ∃ (φ:SchwartzMap (V s) ℝ) (g:SchwartzMap (V s) ℂ),(∫ x,φ x)=1 ∧ HasCompactSupport (g:V s→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧ ∀
      (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (_pos:∀ i a,0<p i {a})
      (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (_mc:∀ i,Measurable (code i))
      (_rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
      (d:∀ i,A i→ℝ) {m D:ℝ} (_hm:0<m) (_hd:∀ i a,m≤d i a) (_hD:0≤D) (_hmax:∀ i a,d i a≤D) (_pad:∀ i,A i)
      (_hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) {R:ℝ} (_hR:0≤R) (_rad:∀ x,‖RealStopGeometry.eval code x‖≤R)
      (_full:∀ A':(∀ i,T i)→L[ℝ]ℝ,‖A'‖=1 → ∃ x y,A' (RealStopGeometry.eval code x)≠A' (RealStopGeometry.eval code y))
      (K:Set Z) (_comp:IsCompact K) (Ω:Set (V s)) (_co:IsCompact Ω) (_hn:∀ θ∈Ω,θ≠0)
      (P₀:Z→F→L[ℝ]V s) (D₀:Z→(∀ i,T i)→L[ℝ](F→L[ℝ]V s)) (C:Z→F≃L[ℝ]F)
      (_hp:ContinuousOn P₀ K) (_hder:ContinuousOn D₀ K) (_hc:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
      (_sur:∀ z∈K,Surjective (P₀ z)) (_mot:∀ z∈K,∀ i:Fin s,∃ v:(∀ i,T i),row (D₀ z v) i∉(P₀ z).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D₀ z v) j=0)
      (p':∀ j,Measure (Ac j)) [∀ j,IsProbabilityMeasure (p' j)]
      (Lc:∀ j,Ac j→Tc j→L[ℝ]Tc j) (bc:∀ j,Ac j→Tc j) (ec:∀ j,(ℕ→Ac j)→Tc j),
      (∀ j,Measurable (ec j)) → (∀ j x,ec j x=bc j (x 0)+Lc j (x 0) (ec j (fun l=>x (l+1)))) →
      ∀ (dc:∀ j,Ac j→ℝ) (pc:∀ j,Ac j),(∀ j a x,‖Lc j a x‖=exp (-dc j a)*‖x‖) →
      ∀ Dc:ℝ,0≤Dc → (∀ j a,dc j a≤Dc) → ∀ m':ℝ,∀ hm':0<m',∀ hd':(∀ j a,m'≤dc j a),∀ Rc:ℝ,0≤Rc → (∀ x,‖RealStopGeometry.eval ec x‖≤Rc) →
      ∀ (e:(∀ j,Tc j)≃L[ℝ]F) (f:(∀ i,T i)×(∀ j,Tc j)→V s),
      Measurable f → ∀ (P:(∀ j,Tc j)→(∀ i,T i)→F→L[ℝ]V s) (dP:(∀ j,Tc j)→(∀ i,T i)→(∀ i,T i)→L[ℝ](F→L[ℝ]V s))
      (Kp:ℝ),0≤Kp → ∀ (core:Set (F→L[ℝ]V s)),
      let ξ:=(addressLaw p').map (RealStopGeometry.eval ec)
      let ν:=(addressLaw p).map (RealStopGeometry.eval code)
      OriginalPinPhysicalNeighborhood.Around ξ e.toContinuousLinearMap g Ω core →
      ∃ O:Set (F→L[ℝ]V s),IsOpen O ∧ core⊆O ∧ ∀ (v:Rect Ac) (U:Set (∀ i,T i)),MeasurableSet U →
      ∀ (Kc r:ℝ),0≤Kc → 0<r →
      (∀ z∈rectangle v,Measurable (P (RealStopGeometry.eval ec z))) →
      (∀ a∈U,∀ z∈rectangle v,∀ y∈ball (RealStopGeometry.eval ec z) r,HasFDerivAt (fun y=>f (a,y)) ((P y a).comp e.toContinuousLinearMap) y) →
      (∀ a∈U,∀ z∈rectangle v,∀ y∈ball (RealStopGeometry.eval ec z) r,‖(P y a).comp e.toContinuousLinearMap-(P (RealStopGeometry.eval ec z) a).comp e.toContinuousLinearMap‖≤Kc*‖y-RealStopGeometry.eval ec z‖) →
      (∀ z∈rectangle v,∀ a∈U,∀ w∈ball a r,HasFDerivAt (P (RealStopGeometry.eval ec z)) (dP (RealStopGeometry.eval ec z) w) w) →
      (∀ z∈rectangle v,∀ a∈U,∀ w∈ball a r,‖dP (RealStopGeometry.eval ec z) w-dP (RealStopGeometry.eval ec z) a‖≤Kp*‖w-a‖) →
      (∀ z∈rectangle v,∀ B∈frames Lc dc pc,∀ C':F≃L[ℝ]F,C'.toContinuousLinearMap.comp e.toContinuousLinearMap=e.toContinuousLinearMap.comp B →
        ∀ a∈U,∃ j∈K,P (RealStopGeometry.eval ec z) a=P₀ j ∧ dP (RealStopGeometry.eval ec z) a=D₀ j ∧ C'=C j ∧ (P₀ j).comp (C j).toContinuousLinearMap∈O) →
      ∀ δ:ℝ,0<δ → ∀ᵐ a ∂ν.restrict U,Test p' (fun j l y=>bc j l+Lc j l y) ec v (fun y=>f (a,y)) dc pc hm' hd' φ δ:=by
  classical
  obtain ⟨φ,g,one,cg,supp,test⟩:=OriginalPinParameterTest.local_test (A:=Ac) (T:=Tc) (X:=(∀ i,T i)) (EuclideanSpace.basisFun (Fin s) ℝ)
  refine ⟨φ,g,one,cg,supp,?_⟩
  intro p _ pos L b code mc rec d m D hm hd hD hmax pad hL R hR rad full K comp Ω co hn P₀ D₀ C hp hder hc sur mot p' _ Lc bc ec mec er dc pc lc Dc hDc maxc m' hm' hd' Rc hRc cr e f mf P dP Kp kp core ξ ν gain
  have ev:Measurable (RealStopGeometry.eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map ev.aemeasurable
  obtain ⟨c,cp,H,fin,O,hO,inc,win⟩:=OriginalPinStrictPinWindow.windows p pos L b code mc rec d hm hd hD hmax pad hL hR rad full K comp Ω co hn P₀ D₀ C hp hder hc sur mot ξ e.toContinuousLinearMap g core gain Kp kp
  refine ⟨O,hO,inc,?_⟩
  intro v U mU Kc r kc hr meas dd dl dp pl match' δ hδ
  apply test p' v Lc bc ec mec er dc pc lc m' hm' hd' Rc hRc cr (ν.restrict U) (by rw [Measure.restrict_apply_univ];exact prob_le_one) U (ae_restrict_mem mU)
    f (fun a x=>(P x a).comp e.toContinuousLinearMap) mf Kc r kc hr dd dl _ δ hδ
  refine ⟨c,(2*R+1)/r,H,cp,fin,?_⟩
  intro M big min' z hz B hB
  obtain ⟨_,C'',_,inter⟩:=OriginalPinFrameOrbit.family e Lc dc pc lc hDc maxc
  let j':closure (frames Lc dc pc):=⟨B,subset_closure hB⟩
  let C':=C'' j'
  have frame:C'.toContinuousLinearMap.comp e.toContinuousLinearMap=e.toContinuousLinearMap.comp B:=inter j'
  have matchData:=match' z hz B hB C' frame
  have small:M⁻¹*(2*R+1)≤r:=by
    have h:2*R+1≤M*r:=(div_le_iff₀ hr).mp min'
    calc
      _≤M⁻¹*(M*r):=mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (zero_le_one.trans big))
      _=r:=by rw [←mul_assoc,inv_mul_cancel₀ (zero_lt_one.trans_le big).ne',one_mul]
  have result:=win U mU r hr (P (RealStopGeometry.eval ec z)) (dP (RealStopGeometry.eval ec z)) C' (meas z hz) matchData (dp z hz) (pl z hz) M big small
  convert result using 1;apply lintegral_congr;intro a
  have eq:((P (RealStopGeometry.eval ec z) a).comp e.toContinuousLinearMap).comp B= ((P (RealStopGeometry.eval ec z) a).comp C'.toContinuousLinearMap) ∘ e.toContinuousLinearMap:=by
    funext y;exact congrArg (P (RealStopGeometry.eval ec z) a) (congrArg (fun A:((∀ j,Tc j)→L[ℝ]F)=>A y) frame).symm
  rw [eq];rfl
#print axioms local_test
end ConditionalPowers.OriginalPinOpenCellTest
