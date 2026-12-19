import MultiplicativeConvolutions.NaturalAffineRate
import MultiplicativeConvolutions.UniformEntropyCertificate
/-! Finite-depth comparison local in the coefficient budget, uniform in the observation. Its consequence is the original natural-grid lower inequality on one open neighbourhood of any readout of high rate. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalNaturalEntropy
open MultiplicativeConvolutions.NaturalAffineRate MultiplicativeConvolutions.UniformEntropyCertificate
open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)

open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock

open MultiplicativeConvolutions.OriginalShiftedPrefixChannel

open MultiplicativeConvolutions.ActualPhysicalStationarity
open MultiplicativeConvolutions.IntegratedPrefixEndpoints
open MultiplicativeConvolutions.CalendarBlockCenterEntropy

open MultiplicativeConvolutions.HaarUnitPrefixRate
open MultiplicativeConvolutions.AveragedPrefixPrecision
open MultiplicativeConvolutions.IntrinsicPrefixRate

open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.StrictPrefixExtraPrecision
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock

open MultiplicativeConvolutions.OriginalAffineExtraPrecision
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.RightAssociatedExchange

set_option maxHeartbeats 650000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hW in
theorem natural_steady_gap (A : Budget (J:=J) C B) (n : ℕ) :
    |originalJn C μ g s e hδ hE p H A.val 0 n-steadyEntropy A.val C B μ g s p H n|≤
      Real.log (5^(Fintype.card J):ℕ)+Real.log (5^(Fintype.card J):ℕ)+centerCost J B:=by
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  let F := physicalCalendarPair (V:=V) s
  let S := Measure.pi (fun _ : J=>unitShift)
  let cost := Real.log (5^(Fintype.card J):ℕ)
  haveI : IsProbabilityMeasure G := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q;infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  have hCal : ∀ᵐ x ∂Q,supportedCalendar μ g (F x).2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=G) (ν:=calLaw μ g)).ae (supportedCalendar_ae μ g)
  let R (u : J→ℝ) := rawMean A.val C μ g e hδ hE Q F n 1 (fun _=>u)
  let Z := shiftMean A.val C μ g e hδ hE Q F S n 1
  have hg (u : J→ℝ) : |R u-R 0|≤cost := by
    have hI (v : J→ℝ) := raw_integrable A.val C μ g e hδ hE Q F hF hPos n 1 (fun _=>v) measurable_const
    apply integral_abs_diff_le Q _ _ (hI u) (hI 0)
    apply Eventually.of_forall
    intro x
    let k := calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2
    let w := stoppedPrefixWeight μ g k (F x).2
    let X := translatedPrefixCenter A.val C (F x).1 n 0 (k:=k)
    have HH (u v : J→ℝ) := grid_comparison w (fun _=>ENNReal.toReal_nonneg)
      (stoppedPrefixWeight_sum μ g k (F x).2) X u v 1 1 zero_le_one zero_lt_one le_rfl
    change |FiniteReportEntropy.H w (fun v=>shiftedIndex 1 u (X v))-FiniteReportEntropy.H w (fun v=>shiftedIndex 1 0 (X v))|≤Real.log (5^(Fintype.card J):ℕ)
    exact abs_sub_le_iff.mpr ⟨by linarith only [HH u 0],by linarith only [HH 0 u]⟩
  have hz : |Z-R 0|≤cost := shiftMean_close A.val C μ g e hδ hE Q F hF hPos S n 1 (R 0) cost hg
  have hc : |affineMean A.val C μ g e hδ hE Q F S n 1-Z|≤cost :=
    affineMean_close A.val C μ g e hδ hE Q F hF hPos S n 1 zero_lt_one s b σ hs hMaps hCal
  have hh : |R 0-steadyEntropy A.val C B μ g s p H n|≤centerCost J B :=
    actual_unit_prefix_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW A n
  simp only [originalJn,zero_mul,Real.exp_zero]
  exact ((abs_sub_le _ Z _).trans (add_le_add hc ((abs_sub_le _ (R 0) _).trans (add_le_add hz hh)))).trans_eq (by ring)

set_option maxHeartbeats 800000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem lower_near (T : Set (J→I→ℝ)) (hT : ∀ P∈T,∀ j,diameterBudget P C j≤B)
    (P : J→I→ℝ) {u : ℝ} (hu : 0≤u) (hgt : u < intrinsic C μ g s e hδ hE p H P) :
    ∃ O : Set (J→I→ℝ),IsOpen O ∧ P∈O ∧ ∃ M : ℝ,∀ R∈O,R∈T→∀ n : ℕ,
      u*n-M≤originalJn C μ g s e hδ hE p H R 0 n:=by
  let Jn (n : ℕ) (R : J→I→ℝ):=originalJn C μ g s e hδ hE p H R 0 n
  let F (n : ℕ) (R : J→I→ℝ):=steadyEntropy R C B μ g s p H n
  haveI : IsProbabilityMeasure (normalized s p H):=normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  apply local_lower Jn F (intrinsic C μ g s e hδ hE p H) T
    (Real.log (5^(Fintype.card J):ℕ)+Real.log (5^(Fintype.card J):ℕ)+centerCost J B) (blockCost J B)
    (fun n=>continuous_originalJn C μ g s e hδ hD hE p hp hp1 H hW 0 n)
    (fun R _ n=>(steadyEntropy_band R C B μ g s p H n).1)
    (fun R hR m n=>?_) (fun R hR n=>natural_steady_gap C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 H hW ⟨R,hT R hR⟩ n)
    (natural_originalJn_rate C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW P) hu hgt
  simpa only [F,Nat.cast_add] using steadyEntropy_superadditive R C B μ g s p H e σ hde hs hs₀ hδ hD hE (fun i j=>(hp i j).le) hp1 hμ W hW (hT R hR) b hMaps (m:ℝ) (n:ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
end MultiplicativeConvolutions.LocalNaturalEntropy
