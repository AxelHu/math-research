import MultiplicativeConvolutions.FixedPrefixGeometry
import MultiplicativeConvolutions.FixedPrefixGridTransport
import MultiplicativeConvolutions.CoordinateProjectionParameters
import MultiplicativeConvolutions.OriginalClockBlockEntropy

/-! Compare an actual full-length identity observation at any physical
state with the corresponding fixed-prefix report, for *any* path law
(including the prior and the true posterior of a full calendar). -/
noncomputable section
namespace MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MeasureTheory Set
open MultiplicativeConvolutions.FixedPrefixGeometry
open MultiplicativeConvolutions.FixedPrefixGridTransport
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ActualClockRescaling
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}

def idMatrix (I : Type*) [Fintype I] := readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)
theorem read_id (x : I→ℝ) : matrixRead (idMatrix I) x=x := by
  change matrixLinear (idMatrix I) x=_
  rw [idMatrix,linear_readMatrix]
  change coords (coords.symm x)=x
  exact LinearEquiv.apply_symm_apply _ _

theorem full_fixed_gap (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ)
    (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z) (hs : ∀ i j,0 < abs (s i j))
    {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j) (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*a)
    (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1) (Q : Measure (Letters m)) [IsProbabilityMeasure Q]
    (B : ℕ) (hB : ∀ i,(C i).D≤B) (hP : ∀ i,diameterBudget (idMatrix I) C i≤B) :
    |obsEntropy Q (fun x=>floorWord (radius B t) (fun i=>Real.exp t*obs (idMatrix I) C v₀ x i))-
      H (fun w=>(Q.map (pre (X:=fun i=>Fin (m i)) (fun _=>K))).real {w})
      (fun w=>shiftedIndex (Real.exp t) 0 (centerFromWord C v₀ w))|≤
      Real.log ((2*(B+1)+1)^(Fintype.card I):ℕ) := by
  let n := fun _ : I=>K
  have bound {z : ℝ} (hz : |z|≤B) : |Real.exp t*z|≤radius B t := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp t*(B:ℝ) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ ≤ 2*Real.exp t*(B:ℝ) := by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)]
      _ ≤ _ := radius_bound B t
  apply close_prefix_grid Q (pre (X:=fun i=>Fin (m i)) n) (measurable_pre _) (obs (idMatrix I) C v₀)
    (centerFromWord C v₀) _ (Real.exp t) B (radius B t)
  · intro x i
    simpa only [obs,read_id] using (full_to_fixed C b s hC hs ha K t ht v₀ hv x i).trans (hB i)
  · exact fun x i=>bound ((readout_bound (idMatrix I) C v₀ hv x i).trans (hP i))
  · intro w i
    apply bound
    simpa only [read_id] using (prefix_center_bound (idMatrix I) C v₀ hv w i).trans (hP i)
  · exact (measurable_obs (idMatrix I) C).comp (measurable_const.prodMk measurable_id)
end MultiplicativeConvolutions.IdentityFullPrefixEntropy
