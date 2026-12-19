import MultiplicativeConvolutions.ReportListComparison
import MultiplicativeConvolutions.ObservationKernelAmbiguity
import MultiplicativeConvolutions.AffinePrefixReport
import MultiplicativeConvolutions.OriginalRateKernelInvariant

/-! A coordinate-free finite, unclipped prefix comparison: nested
kernels yield a uniform one-sided inequality, independent of both
origins, the scale, and the word distribution. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteReadoutKernel
open MeasureTheory
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.ObservationKernelAmbiguity
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.AffinePrefixReport
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ProjectionGridAmbiguity
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical BigOperators ENNReal
variable {X I J K W : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype W]

omit [Fintype I] in
theorem finite_kernel_bound [AddCommGroup X] [Module ℝ X] (A : X→ₗ[ℝ](J→ℝ)) (B : X→ₗ[ℝ](K→ℝ))
    (h : LinearMap.ker B≤LinearMap.ker A) :
    ∃ c : ℝ,∀ (p : W→ℝ), (∀ w,0≤p w)→(∑ w,p w=1)→∀ (Y : W→X) (a : ℝ) (u : J→ℝ) (v : K→ℝ),
    H p (fun w=>shiftedIndex a u (A (Y w)))≤H p (fun w=>shiftedIndex a v (B (Y w)))+c := by
  obtain ⟨D,hD⟩ := factor_controls_scaled_fibers A B h
  refine ⟨Real.log ((2*(D+1)+1)^(Fintype.card J):ℕ),?_⟩
  intro p hp h1 Y a u v
  obtain ⟨T,hT,hM⟩ := observation_lists_from_fibers (fun w=>A (Y w)) (fun w=>B (Y w)) D a u v
    (fun x y=>hD a v (Y x) (Y y))
  exact H_le_of_list p hp h1 _ _ T hM _ hT

-- The capacity is chosen from the fixed matrices, before the prefix type.
theorem affine_kernel_bound {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
    [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
    (A : J→I→ℝ) (B : K→I→ℝ) (h : LinearMap.ker (matrixLinear B)≤LinearMap.ker (matrixLinear A)) :
    ∃ c : ℝ,∀ (x : State I×Flat V) (n a : ℝ) (u : J→ℝ) (v : K→ℝ),
      affineAt A C μ g e hδ hE n a x u≤affineAt B C μ g e hδ hE n a x v+c := by
  obtain ⟨D,hD⟩ := factor_controls_scaled_fibers (matrixLinear A) (matrixLinear B) h
  refine ⟨Real.log ((2*(D+1)+1)^(Fintype.card J):ℕ),?_⟩
  intro x n a u v
  let k := calCut e hδ hE n (fun i=>(x.1 i).1) x.2
  let Y (w : Prefix k (fun i=>Fin (m i))) (i : I) :=
    Real.exp n*((x.1 i).2*wordMap (C i).S (k i) (extendCutWord w i) 0)
  have hA (w : Prefix k (fun i=>Fin (m i))) : affineRead A C x.1 n w=matrixLinear A (Y w) := (matrixRead_scaled A _ _).symm
  have hB (w : Prefix k (fun i=>Fin (m i))) : affineRead B C x.1 n w=matrixLinear B (Y w) := (matrixRead_scaled B _ _).symm
  obtain ⟨L,hL,hM⟩ := observation_lists_from_fibers (fun w=>matrixLinear A (Y w)) (fun w=>matrixLinear B (Y w))
    D a u v (fun x y=>hD a v (Y x) (Y y))
  change H (stoppedPrefixWeight μ g k x.2) (fun w=>shiftedIndex a u (affineRead A C x.1 n w))≤
    H (stoppedPrefixWeight μ g k x.2) (fun w=>shiftedIndex a v (affineRead B C x.1 n w))+_
  simp_rw [hA,hB]
  exact H_le_of_list _ (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k x.2) _ _ L hM _ hL

end MultiplicativeConvolutions.FiniteReadoutKernel
