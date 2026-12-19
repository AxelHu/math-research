import MultiplicativeConvolutions.FixedCalendarPrefixLaw
import MultiplicativeConvolutions.IdentityFullPrefixEntropy

/-! For the unconditioned original words the identical fixed cut is a
true independent product, not a further conditioning parameter. -/
noncomputable section
namespace MultiplicativeConvolutions.FixedPriorMeanGap
open Set MeasureTheory
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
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
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.FixedCalendarPrefixLaw
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j)
include hC hs ha in
theorem prior_mean_gap (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*a)
    (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1) (B : ℕ) (hB : ∀ i,(C i).D≤B) (hP : ∀ i,diameterBudget (idMatrix I) C i≤B) :
    let n := fun _:I=>K
    let ρ := fun j : Σ i,Fin (n i)=>μ j.1
    let Q := Measure.infinitePi (fun p : I×ℕ=>μ p.1)
    obsEntropy Q (fun x=>floorWord (radius B t) (fun i=>Real.exp t*obs (idMatrix I) C v₀ x i)) ≤
      H (word ρ) (fun w=>shiftedIndex (Real.exp t) 0 (centerFromWord C v₀ (n:=n) w))+
        Real.log ((2*(B+1)+1)^(Fintype.card I):ℕ) := by
  intro n ρ Q
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun p : I×ℕ=>μ p.1)))
  have h := full_fixed_gap C b s hC hs ha K t ht v₀ hv Q B hB hP
  have he (w : Prefix n (fun i=>Fin (m i))) : (Q.map (pre n)).real {w}=word ρ w := by
    change (((Measure.infinitePi (fun p : I×ℕ=>μ p.1)).map (pre (X:=fun i=>Fin (m i)) n)) {w}).toReal=_
    rw [pre_map (X:=fun i=>Fin (m i)) (fun p : I×ℕ=>μ p.1) n,Measure.pi_singleton,ENNReal.toReal_prod];rfl
  rw [funext he] at h
  linarith only [(abs_le.mp h).2]
end MultiplicativeConvolutions.FixedPriorMeanGap
