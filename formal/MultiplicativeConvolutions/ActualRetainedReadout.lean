import MultiplicativeConvolutions.TruePieceMeasure
import MultiplicativeConvolutions.OutsideActualNoise
/-! A genuine independent spare posterior is used, and both the uniform-support and annular-decay hypotheses for a single retained term are discharged on the same original address. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualRetainedReadout
open MeasureTheory Set
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.RevealedLabelSparseNoise MultiplicativeConvolutions.GenuineNoiseFourier
open MultiplicativeConvolutions.OutsideActualNoise MultiplicativeConvolutions.TruePieceMeasure
open MultiplicativeConvolutions.RetainedOriginalBand MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CanonicalSpareDecay MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CalendarGeometryHit MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.DependentStoppedCalendarLaw MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.MeasureLawFourier MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.MeasureBandConvolution MultiplicativeConvolutions.DyadicSchwartzCutoff
open MultiplicativeConvolutions.CoordinateBallEnergy
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ} {h q : ℕ} [NeZero q]
  (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
theorem good_piece {a : ℝ} (ha : 0<a) (hs : ∀ i j,0<abs (s i j)) (hA : ∀ i j,a≤clockDuration (s i) j)
    (Kp : Set (Fin q→I→ℝ)) (hKp : IsCompact Kp) (F : (I→ℝ)→Fin q→ℝ) (K : Set (I→ℝ)) :
    ∃ H : ℝ,0≤H ∧ ∀ (x : I→ℝ),x∈K→differentialMatrix F x∈Kp→∀ {W : ℝ} (z : State I),valid W z→
      ∀ (ω : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) (ret : Measure (Letters (fun i=>Fintype.card (Fin h→Fin (m i))))) [IsFiniteMeasure ret],ret univ≤1→
      ∀ (c : EuclideanSpace ℝ (Fin q)) {N τ ε δ : ℝ},0<N→0<τ→
      let R:=N*τ
      let P:=differentialMatrix F x
      let cal:=calendarPath (fun i=>observed (s i) (u i) (v i) hh) ω
      let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
      let μg:=ret.map (obs P S z)
      let ν:=(Measure.pi (fun _ : I=>law fair)).map (projected b s u v hh a P z cal)
      let out:=affineLaw (convolveLaw (μg.map eucl) ν) c τ
      (x,ω)∉bad b s u v hh W K F (lower q*R) (upper q*R) (R^(-δ)) z →
      (∀ y,μg {w | coordinateHit (Real.log R) y w}≤ENNReal.ofReal (R^(-((q:ℝ)-ε)))) →
      (∫ y,‖smoothLaw out (scaledBand N (baseBand (EuclideanSpace ℝ (Fin q)))) y‖) ≤
        H*R^(-δ+ε/2)+R⁻¹*(∫ y,‖y‖*‖baseBand (EuclideanSpace ℝ (Fin q)) y‖) := by
  obtain ⟨B,_,hB⟩:=supported_pieces C b s u v hh ha Kp hKp
  obtain ⟨H,hH,h₀⟩:=one_retained_band (J:=Fin q) B
  refine ⟨H,hH,?_⟩
  intro x hx hP W z hz ω ret _ hret c N τ ε δ hN hτ R P cal S μg ν out hgood hball
  have hO : Measurable (obs P S z):=(measurable_obs P S).comp (measurable_const.prodMk measurable_id)
  have hμ : μg univ≤1 :=by change (ret.map _) univ≤1;rw [Measure.map_apply hO MeasurableSet.univ,preimage_univ];exact hret
  haveI : IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map (measurable_projected b s u v hh ha P z cal).aemeasurable
  exact h₀ μg ν c hN hτ hμ (by simpa only [Fintype.card_fin] using hball)
    (outside_noise q b s u v hh ha hs hA z hz F x hx ω hgood)
    (hB P hP z (fun i=>(hz i).2) cal ret c hτ)
end MultiplicativeConvolutions.ActualRetainedReadout
