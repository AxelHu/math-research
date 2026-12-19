import MultiplicativeConvolutions.TruePieceMeasure
import MultiplicativeConvolutions.PosteriorMixtureKernel
import MultiplicativeConvolutions.OriginalGoodCalendarBand
/-! The full posterior-coin output is exactly the actual affine image of a fresh copy of the original source, including the center correction used by the conditional entropy readout. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualAffineMixture
open MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.TruePieceMeasure MultiplicativeConvolutions.OriginalGoodCalendarBand
open MultiplicativeConvolutions.MarkedBlockSourceLaw MultiplicativeConvolutions.GenuineNoiseFourier
open MultiplicativeConvolutions.CanonicalBlockModel MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.MeasureLawFourier MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.BernoulliPrefixLaw MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.TrueCylinderResampling MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped ProbabilityTheory
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ} {h q : ℕ}
variable (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
def linearized (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ) (x : I→ℝ) :=
    c+τ•eucl (matrixRead P (fun i=>(z i).2*(x i-(canonicalCoding (C i) (u i) (v i) hh).center)))
def output (a : ℝ) (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ)
    (p : (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i))))×(I→ℕ→Fin 2)) :=
    c+τ•(eucl (obs P (fun i=>canonicalCoding (C i) (u i) (v i) hh) z p.1.2)+projected b s u v hh a P z p.1.1 p.2)
theorem measurable_linearized (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ) :
    Measurable (linearized C u v hh P z c τ) :=
  measurable_const.add (measurable_const.smul (continuous_eucl.measurable.comp ((measurable_matrixRead P).comp
    (measurable_pi_lambda _ (fun i=>measurable_const.mul ((measurable_pi_apply i).sub_const _))))))
theorem measurable_output {a : ℝ} (ha : 0<a) (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ) :
    Measurable (output C b s u v hh a P z c τ) := by
  apply measurable_const.add;apply measurable_const.smul;apply Measurable.add
  · exact continuous_eucl.measurable.comp ((measurable_obs P _).comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
  · apply continuous_eucl.measurable.comp
    apply (measurable_matrixRead P).comp
    apply measurable_pi_lambda;intro i
    exact measurable_const.mul ((measurable_pi_apply i).comp ((measurable_spare b s u v hh ha).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
theorem output_eq (a : ℝ) (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ)
    (y : (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i))))×(I→ℕ→Fin 2)) :
    linearized C u v hh P z c τ (canon C u v hh y.1.2+spare b s u v hh a y.1.1 y.2)=output C b s u v hh a P z c τ y := by
  change c+τ•_ = c+τ•_
  apply congrArg (fun v=>c+τ•v)
  apply WithLp.ofLp_injective
  ext j
  let A:=canon C u v hh y.1.2
  let B:=spare b s u v hh a y.1.1 y.2
  let d (i:I):=(canonicalCoding (C i) (u i) (v i) hh).center
  change (∑ i,P j i*((z i).2*((A i+B i)-d i)))=(∑ i,P j i*((z i).2*(A i-d i)))+∑ i,P j i*((z i).2*B i)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  ring
private theorem map_eq_of_source {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {M : Measure X} {S : Measure Y} (f : X→Y) (g : Y→Z) (e : X→Z)
    (hs : S=M.map f) (hf : Measurable f) (hg : Measurable g) (he : ∀ x,g (f x)=e x) :
    S.map g=M.map e := by rw [hs,Measure.map_map hg hf,show g ∘ f=e from funext he]
theorem full_affine (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z) (hs : ∀ i j,0<abs (s i j))
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (huv : ∀ i,u i≠v i)
    (P : Fin q→I→ℝ) (z : State I) (c : EuclideanSpace ℝ (Fin q)) (τ : ℝ) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let g:=fun i=>observed (s i) (u i) (v i) hh
    let κ:=productPosterior (fun p : I×ℕ=>ρ p.1) (fun p=>g p.1)
    ((sourceLaw C μ).map (linearized C u v hh P z c τ))=
      (((calLaw ρ g) ⊗ₘ κ).prod (Measure.pi (fun _ : I=>law fair))).map (output C b s u v hh a P z c τ) := by
  intro ρ g κ
  let f (y : (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i))))×(I→ℕ→Fin 2)):=canon C u v hh y.1.2+spare b s u v hh a y.1.1 y.2
  exact map_eq_of_source f (linearized C u v hh P z c τ) (output C b s u v hh a P z c τ)
    (marked_law C μ b s u v hh hC hs ha hA huv)
    (((measurable_canon C u v hh).comp (measurable_snd.comp measurable_fst)).add
      ((measurable_spare b s u v hh ha).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    (measurable_linearized C u v hh P z c τ) (output_eq C b s u v hh a P z c τ)
end MultiplicativeConvolutions.ActualAffineMixture
