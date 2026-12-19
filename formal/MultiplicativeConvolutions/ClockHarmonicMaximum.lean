import MultiplicativeConvolutions.ActualClockReachClosure
import MultiplicativeConvolutions.ActualPhysicalStationarity

/-! From a zero of a nonnegative harmonic observable, all genuinely
reachable positive-probability states are zeros. Density and continuity
then give the maximum principle on the original compact state space. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockHarmonicMaximum

open Filter Set Topology MeasureTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.ClockWordCylinder
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.ActualClockReachClosure
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ActualPhysicalStationarity
open scoped Classical BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ}

theorem wordWeight_pos {J : Type*} (p : J→ℝ) (hp : ∀ j,0<p j) (w : List J) :
    0<wordWeight p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons j w ih =>
    change 0<p j*wordWeight p w
    exact mul_pos (hp j) ih

theorem kernel_zero_on_good_word (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0<p i j) (K : ℕ) (t : ℝ) (v : clockGroup s) (f : clockGroup s→ℝ≥0∞)
    (hzero : kernel s p K t f v=0) (w : Words n K) (hw : w∈goodWords s t v K) :
    f (v+wordShift s t w)=0 := by
  let P (w' : Words n K) :=
    ∏ i,outgoingArm (p i) (clockDuration (s i)) (delay s i v) t (w' i).val
  have h := Finset.single_le_sum (f:=fun w'=>P w'*f (v+wordShift s t w'))
    (fun w' _=>zero_le _) (Finset.mem_univ w)
  change P w*f (v+wordShift s t w)≤kernel s p K t f v at h
  rw [hzero] at h
  have hw' := (Finset.mem_filter.mp hw).2
  have hP : P w≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold outgoingArm
    rw [if_pos (hw' i)]
    exact (ENNReal.ofReal_pos.mpr (wordWeight_pos _ (hp i) _)).ne'
  have hz : P w*f (v+wordShift s t w)=0 := le_antisymm h (zero_le _)
  exact (mul_eq_zero.mp hz).resolve_left hP

omit [Fintype I] in
theorem continuous_physical (s : ∀ i,Fin (n i)→ℝ) :
    Continuous (fun v : clockGroup s=>embedState v.val) := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun v : clockGroup s=>v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hS : Continuous signValue := continuous_of_discreteTopology
  exact hi.fst.prodMk ((hS.comp hi.snd).mul (Real.continuous_exp.comp hi.fst.neg))

variable [∀ i,NeZero (n i)]

theorem original_clock_maximum_principle (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<p i j) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (b : ∀ i,Fin (n i)) (v : clockGroup s) (hv : ∀ i,0≤delay s i v)
    (f : State I→ℝ≥0∞) (hf : Continuous f)
    (hzero : ∀ t,0≤t→
      (∫⁻ x,f (advance s ha hA t (embedState v.val) x) ∂Measure.pi (fun i=>law (μ i)))=0) :
    ∀ y∈clockStateSpace s (fun i=>clockDuration (s i) (b i)), f (embedState y.val)=0 := by
  have hReach : reachedAfter s v 0 ⊆ {y | f (embedState y.val)=0} := by
    intro y hy
    obtain ⟨t,ht,K,w,hw,rfl⟩ := hy
    obtain ⟨M,hM⟩ := exists_nat_gt (t/a)
    let N := max K M
    have htN : t≤(N:ℝ)*a :=
      ((div_lt_iff₀ ha).mp hM).le.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right K M) ha.le)
    let w' : Words n N := fun i=>⟨(w i).val,
      boundedWords_mem.mpr ((boundedWords_mem.mp (w i).property).trans (le_max_left K M))⟩
    have hw' : w'∈goodWords s t v N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    have hEq := actual_lintegral_eq_word_kernel s hs p μ (fun i j=>(hp i j).le) hμ
      ha hA N t v hv htN f
    have h0 := hEq.symm.trans (hzero t ht)
    exact kernel_zero_on_good_word s p hp N t v (fun z=>f (embedState z.val)) h0 w' hw'
  have hClosed : IsClosed {y : clockGroup s | f (embedState y.val)=0} :=
    isClosed_eq (hf.comp (continuous_physical s)) continuous_const
  intro y hy
  exact closure_minimal hReach hClosed (stateSpace_subset_reachClosure s
    (fun i j=>ha.trans_le (hA i j)) v b 0 hy)

end MultiplicativeConvolutions.ClockHarmonicMaximum
