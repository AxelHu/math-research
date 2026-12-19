import MultiplicativeConvolutions.MarkedBlockSourceLaw
import MultiplicativeConvolutions.CanonicalSpareDecay
import MultiplicativeConvolutions.CoordinateBallEnergy
/-! On an actual addressed calendar, the Fourier transform of the signed, projected genuine noise law is exactly the sparse product transform at the transposed physical frequency. -/
noncomputable section
namespace MultiplicativeConvolutions.GenuineNoiseFourier
open Set Metric MeasureTheory Matrix
open MultiplicativeConvolutions.MarkedBlockSourceLaw MultiplicativeConvolutions.CanonicalSpareDecay
open MultiplicativeConvolutions.ClockMatrixObservations MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualBoundedFinalStates MultiplicativeConvolutions.StateDiagonalEquivalence
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.InfiniteSparseFourier MultiplicativeConvolutions.SparseFourierBoxes
open MultiplicativeConvolutions.ActualFreshCalendarAverage MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.BlockedSpareResampling MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedAffineCoding MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.AnnularEventMeasurability MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.CanonicalRateParameters MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.DependentStoppedCalendarLaw MultiplicativeConvolutions.ActualDifferentialRows
open scoped RealInnerProductSpace
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {h q : ℕ}
variable (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
def projected (a : ℝ) (P : Matrix (Fin q) I ℝ) (z : State I)
    (cal : Flat (fun i=>Letter (s i) (u i) (v i) hh)) (w : I→ℕ→Fin 2) :=
  eucl (matrixRead P (fun i=>(z i).2*spare b s u v hh a cal w i))
theorem measurable_projected {a : ℝ} (ha : 0<a) (P : Matrix (Fin q) I ℝ) (z : State I)
    (cal : Flat (fun i=>Letter (s i) (u i) (v i) hh)) : Measurable (projected b s u v hh a P z cal) := by
  apply continuous_eucl.measurable.comp
  apply (measurable_matrixRead P).comp
  apply measurable_pi_lambda
  intro i
  exact measurable_const.mul ((measurable_pi_apply i).comp ((measurable_spare b s u v hh ha).comp (measurable_const.prodMk measurable_id)))

theorem noise_identity {a : ℝ} (ha : 0<a) (hs : ∀ i j,0<abs (s i j)) (hA : ∀ i j,a≤clockDuration (s i) j)
    (P : Matrix (Fin q) I ℝ) (z : State I) {W : ℝ} (hz : valid W z) (ω : Path (fun i=>Fintype.card (Fin h→Fin (m i))))
    (ξ : EuclideanSpace ℝ (Fin q)) :
    let cal:=calendarPath (fun i=>observed (s i) (u i) (v i) hh) ω
    NormSquareFourier.charFun ((Measure.pi (fun _ : I=>law fair)).map (projected b s u v hh a P z cal)) ξ =
      productSparseFourier (calWeights (fun i=>encodedSlope (h:=h) (s i)) (fun i=>pairGap (b i) (s i) (u i) (v i))
      (fun i=>encodedActive (u i) (v i) hh) ω) (diag z hz ((fun j=>ξ j) ᵥ* P)) := by
  intro cal
  rw [NormSquareFourier.charFun,integral_map (f:=fun x=>phase ⟪ξ,x⟫) (measurable_projected b s u v hh ha P z cal).aemeasurable
    (continuous_phase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with w
  apply congrArg phase
  have he (i) : unpack s u v hh cal i=blockCalendar (s i) (u i) (v i) hh (ω i) := by
    funext n
    unfold blockCalendar reveal
    change (encodedSlope (s i) (ω i n),decide (ω i n∈encodedActive (u i) (v i) hh))=_
    by_cases hz : ω i n∈encodedActive (u i) (v i) hh <;> simp [hz]
  have hn (i) : spare b s u v hh a cal w i=sparseSeries (calWeights (fun i=>encodedSlope (h:=h) (s i))
    (fun i=>pairGap (b i) (s i) (u i) (v i)) (fun i=>encodedActive (u i) (v i) hh) ω i) (w i) := by
    unfold spare;rw [he]
    exact labelNoise_reveal (encodedSlope (s i)) (fun j=>blockSlope_ne_zero (s i) (hs i) (decode j))
      (fun j=>block_time_min (s i) (hs i) (hA i) j) _ _ _ _
  rw [PiLp.inner_apply]
  change (∑ j,(∑ i,P j i*((z i).2*spare b s u v hh a cal w i))*ξ j)=_
  simp only [hn,StateDiagonalEquivalence.diag_apply,Matrix.vecMul, dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring
end MultiplicativeConvolutions.GenuineNoiseFourier
