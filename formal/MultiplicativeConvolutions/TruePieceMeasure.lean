import MultiplicativeConvolutions.UniformRetainedSupport
import MultiplicativeConvolutions.RetainedOriginalBand
import MultiplicativeConvolutions.GenuineNoiseFourier

/-! A retained address posterior (or any finite restriction of it) with an independent actual spare coin law produces a true affine piece of uniformly small support. -/
noncomputable section
namespace MultiplicativeConvolutions.TruePieceMeasure
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.MeasureLawFourier
open MultiplicativeConvolutions.ClockMatrixObservations MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.GenuineNoiseFourier MultiplicativeConvolutions.UniformRetainedSupport
open MultiplicativeConvolutions.MarkedBlockSourceLaw MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.BernoulliPrefixLaw MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.BlockLabelMultiplicity
variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
theorem affine_two_pushes (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (U : X→V) (Z : Y→V) (hU : Measurable U) (hZ : Measurable Z) (c : V) (τ : ℝ) :
    affineLaw (convolveLaw (μ.map U) (ν.map Z)) c τ =
      (μ.prod ν).map (fun z=>c+τ•(U z.1+Z z.2)) := by
  unfold affineLaw convolveLaw
  rw [Measure.map_prod_map μ ν hU hZ,Measure.map_map (g:=fun z : V×V=>z.1+z.2) (by fun_prop) (hU.prodMap hZ),
    Measure.map_map (g:=fun x : V=>c+τ•x) (by fun_prop) ((measurable_fst.add measurable_snd).comp (hU.prodMap hZ))]
  rfl

variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ} {h q : ℕ}
variable (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
set_option maxHeartbeats 900000 in
theorem supported_pieces {a : ℝ} (ha : 0<a) (K : Set (Fin q→I→ℝ)) (hK : IsCompact K) :
    ∃ B : ℝ,0≤B ∧ ∀ P∈K,∀ (z : State I), (∀ i,|(z i).2|≤1) →
      ∀ cal (ret : Measure (Letters (fun i=>Fintype.card (Fin h→Fin (m i))))) [IsFiniteMeasure ret]
      (c : EuclideanSpace ℝ (Fin q)) {τ : ℝ},0<τ→
      let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
      let μg:=ret.map (obs P S z)
      let ν:=(Measure.pi (fun _ : I=>law fair)).map (projected b s u v hh a P z cal)
      ∀ᵐ y ∂affineLaw (convolveLaw (μg.map eucl) ν) c τ,y∈closedBall c (τ*B) := by
  obtain ⟨B,hBp,hB⟩:=uniform_support C b s u v hh ha K hK
  refine ⟨B,hBp,?_⟩
  intro P hP z hz cal ret _ c τ hτ S μg ν
  have hO : Measurable (obs P S z):=(measurable_obs P S).comp (measurable_const.prodMk measurable_id)
  have hZ:=measurable_projected b s u v hh ha P z cal
  dsimp only [μg,ν]
  rw [Measure.map_map continuous_eucl.measurable hO,affine_two_pushes _ _ _ _ (continuous_eucl.measurable.comp hO) hZ]
  have hmeas : Measurable (fun p : (Letters (fun i=>Fintype.card (Fin h→Fin (m i))))×(I→ℕ→Fin 2)=>c+τ•((eucl ∘ obs P S z) p.1+projected b s u v hh a P z cal p.2)):=
    measurable_const.add (measurable_const.smul (((continuous_eucl.measurable.comp hO).comp measurable_fst).add (hZ.comp measurable_snd)))
  apply (ae_map_iff (p:=fun y=>y∈closedBall c (τ*B)) hmeas.aemeasurable isClosed_closedBall.measurableSet).mpr
  apply Eventually.of_forall
  intro p
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hτ.le]
  exact mul_le_mul_of_nonneg_left (hB P hP z hz p.1 cal p.2) hτ.le
end MultiplicativeConvolutions.TruePieceMeasure
