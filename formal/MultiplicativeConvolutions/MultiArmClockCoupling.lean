import MultiplicativeConvolutions.RenewalCouplingIntervals
import MultiplicativeConvolutions.ClockActualWordCut

/-! Quantitative time coupling for the original multi-arm clock and the
exact agreement of state displacements when the two prefixes match. -/
noncomputable section
namespace MultiplicativeConvolutions.MultiArmClockCoupling

open MeasureTheory Set
open MultiplicativeConvolutions
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.RenewalCouplingIntervals
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

def exceptionalTimes (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s) (T : ℝ) : Set ℝ :=
  ⋃ i,badTimes (clockDuration (s i)) ha (hA i) (x i) (delay s i v) (delay s i w) T

theorem volume_exceptional_le (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s)
    (hv : ∀ i,0≤delay s i v) (T : ℝ) (N : ℕ) (hT : T≤(N:ℝ)*a) :
    volume (exceptionalTimes s ha hA x v w T)≤
      (N+1:ℕ)*(∑ i, ENNReal.ofReal |delay s i v-delay s i w|) := by
  unfold exceptionalTimes
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>volume_badTimes_le _ ha (hA i) (x i) _ _ T (hv i) N hT

omit [Fintype I] in
theorem equal_cuts_off_exceptional (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s)
    (T t : ℝ) (ht : t∈Icc 0 T) (hx : t∉exceptionalTimes s ha hA x v w T) :
    ∀ i,stateCut s ha hA t (embedState v.val) x i=stateCut s ha hA t (embedState w.val) x i := by
  intro i
  by_contra hi
  exact hx (Set.mem_iUnion.mpr ⟨i,ht,hi⟩)

theorem state_gap_no_exception (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s)
    (T t : ℝ) (ht : t∈Icc 0 T) (hx : t∉exceptionalTimes s ha hA x v w T)
    (N : ℕ) (hv : ∀ i,stateCut s ha hA t (embedState v.val) x i≤N)
    (hw : ∀ i,stateCut s ha hA t (embedState w.val) x i≤N) :
    (v+wordShift s t (actualWords s ha hA N t v x hv))-
      (w+wordShift s t (actualWords s ha hA N t w x hw))=v-w := by
  have hWords : actualWords s ha hA N t v x hv=actualWords s ha hA N t w x hw := by
    funext i
    apply Subtype.ext
    simp only [actualWords,equal_cuts_off_exceptional s ha hA x v w T t ht hx i]
  rw [hWords,add_sub_add_right_eq_sub]

end MultiplicativeConvolutions.MultiArmClockCoupling
