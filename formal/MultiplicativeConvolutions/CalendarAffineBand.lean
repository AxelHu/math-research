import MultiplicativeConvolutions.ActualAffineMixture
import MultiplicativeConvolutions.CalendarMixtureEstimate
/-! Average over the true fresh calendar at a fixed physical representative. The full affine law is the genuine original source. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarAffineBand
open Set ProbabilityTheory MeasureTheory
open MultiplicativeConvolutions.ActualAffineMixture MultiplicativeConvolutions.CalendarMixtureEstimate
open MultiplicativeConvolutions.CanonicalBlockModel MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.ClockMatrixObservations MultiplicativeConvolutions.TruePieceMeasure
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.FairCoinFourier MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.EncodedBlockLaw MultiplicativeConvolutions.MarkovBandNorm
open MultiplicativeConvolutions.GenuineNoiseFourier MultiplicativeConvolutions.MeasureLawFourier
open MultiplicativeConvolutions.IndependentCalendarPosterior MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.AveragedOriginalClockEntropy MultiplicativeConvolutions.ActualFreshCalendarAverage
open scoped ENNReal ProbabilityTheory
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ} {h q : ℕ}
variable (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
theorem exact_piece {a : ℝ} (ha : 0<a) (P : Fin q→I→ℝ) (z : State I) (center : EuclideanSpace ℝ (Fin q)) (τ : ℝ)
    (cal : Flat (fun i=>Letter (s i) (u i) (v i) hh)) (ret : Measure (Letters (fun i=>Fintype.card (Fin h→Fin (m i))))) [IsFiniteMeasure ret] :
    let O:=obs P (fun i=>canonicalCoding (C i) (u i) (v i) hh) z
    let coins:=Measure.pi (fun _ : I=>law fair)
    let S:=projected b s u v hh a P z cal
    (ret.prod coins).map (fun p=>output C b s u v hh a P z center τ ((cal,p.1),p.2)) =
      affineLaw (convolveLaw ((ret.map O).map eucl) (coins.map S)) center τ := by
  intro O coins S
  have hO : Measurable O:=(measurable_obs P _).comp (measurable_const.prodMk measurable_id)
  have hS:=measurable_projected b s u v hh ha P z cal
  rw [Measure.map_map continuous_eucl.measurable hO,affine_two_pushes _ _ _ _ (continuous_eucl.measurable.comp hO) hS]
  rfl
theorem average_fresh (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z) (hs : ∀ i j,0<abs (s i j))
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (huv : ∀ i,u i≠v i)
    (P : Fin q→I→ℝ) (z : State I) (center : EuclideanSpace ℝ (Fin q)) (τ : ℝ)
    {f : EuclideanSpace ℝ (Fin q)→ℂ} (hf : Continuous f) (hi : Integrable f) {M : ℝ} (hM : ∀ y,‖f y‖≤M)
    {D H : ℝ} (hH : 0≤H) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let g:=fun i=>observed (s i) (u i) (v i) hh
    let κ:=productPosterior (fun p : I×ℕ=>ρ p.1) (fun p=>g p.1)
    let coins:=Measure.pi (fun _ : I=>law fair)
    ∀ G : Set (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i)))), MeasurableSet G →
    (∫⁻ cal,κ cal {y | (cal,y)∉G} ∂calLaw ρ g).toReal≤D →
    ∀ Bad : Set (Path (fun i=>Fintype.card (Fin h→Fin (m i)))), MeasurableSet Bad →
    (∀ ω∉Bad,
      let cal:=calendarPath g ω
      let ret:=(κ cal).restrict {y | (cal,y)∈G}
      let O:=obs P (fun i=>canonicalCoding (C i) (u i) (v i) hh) z
      let out:=affineLaw (convolveLaw ((ret.map O).map eucl) (coins.map (projected b s u v hh a P z cal))) center τ
      bandNorm out f≤H) →
    bandNorm ((sourceLaw C μ).map (linearized C u v hh P z center τ)) f≤
      H+(∫ y,‖f y‖)*D+(∫ y,‖f y‖)*(pathLaw ρ).real Bad := by
  intro ρ g κ coins G hG hD Bad hBad hgood
  haveI : IsProbabilityMeasure (pathLaw ρ):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (ρ i))))
  rw [full_affine C b s u v hh μ hC hs ha hA huv P z center τ]
  apply fixed_representative (pathLaw ρ) (calendarPath g) (measurable_calendarPath g) _ (calendarPath_map_eq_prior ρ g)
    κ coins _ (measurable_output C b s u v hh ha P z center τ) hf hi hM G hG Bad hBad hH hD
  intro ω hω
  rw [exact_piece C b s u v hh ha]
  exact hgood ω hω
end MultiplicativeConvolutions.CalendarAffineBand
