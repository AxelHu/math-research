import MultiplicativeConvolutions.JointClockMeasurability
import MultiplicativeConvolutions.MultiArmClockCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrate the actual pathwise coupling in continuous time. The
estimate uses the observable's modulus on pairs with the preserved
state displacement and a bounded penalty for unequal renewal cuts. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockCoupledTimeIntegral

open Filter MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.MultiArmClockCoupling
open MultiplicativeConvolutions.RenewalCouplingIntervals
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

theorem measurable_exceptional (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s) (T : ℝ) :
    MeasurableSet (exceptionalTimes s ha hA x v w T) := by
  unfold exceptionalTimes
  apply MeasurableSet.iUnion
  intro i
  have h (z : clockGroup s) :
      Measurable (fun t : ℝ=>stateCut s ha hA t (embedState z.val) x i) :=
    (measurable_joint_stateCut s ha hA i).comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : ℝ=> (embedState z.val,x)))
  exact measurableSet_Icc.inter (measurableSet_eq_fun (h v) (h w)).compl

omit [Fintype I] in
theorem exceptional_subset_time (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s) (T : ℝ) :
    exceptionalTimes s ha hA x v w T ⊆ Icc 0 T := by
  intro t ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  exact hi.1

theorem groupAdvance_gap_on_match (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s)
    (T t : ℝ) (ht : t∈Icc 0 T) (hx : t∉exceptionalTimes s ha hA x v w T) :
    groupAdvance s ha hA t v x-groupAdvance s ha hA t w x=v-w := by
  apply Subtype.ext
  have h : stateCut s ha hA t (embedState v.val) x =
      stateCut s ha hA t (embedState w.val) x :=
    funext (equal_cuts_off_exceptional s ha hA x v w T t ht hx)
  change shiftByWords s t v.val x _-shiftByWords s t w.val x _=v.val-w.val
  rw [h]
  unfold shiftByWords
  abel

theorem path_time_coupling_integral (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (x : Path n) (v w : clockGroup s)
    (hv : ∀ i,0≤delay s i v) (T : ℝ) (hT : 0≤T) (N : ℕ) (hN : T≤(N:ℝ)*a)
    (f : clockGroup s→ℝ) (hf : Measurable f) {M η : ℝ} (hM : 0≤M) (hη : 0≤η)
    (hfB : ∀ y,|f y|≤M)
    (hfω : ∀ t∈Icc (0:ℝ) T,groupAdvance s ha hA t v x-groupAdvance s ha hA t w x=v-w→
      |f (groupAdvance s ha hA t v x)-f (groupAdvance s ha hA t w x)|≤η) :
    (∫ t in Icc 0 T, |f (groupAdvance s ha hA t v x)-f (groupAdvance s ha hA t w x)|) ≤
      η*T+(2*M)*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|) := by
  let S := Icc (0:ℝ) T
  let E := exceptionalTimes s ha hA x v w T
  let ρ := volume.restrict S
  have hE : MeasurableSet E := measurable_exceptional s ha hA x v w T
  have hES : E ⊆ S := exceptional_subset_time s ha hA x v w T
  have hvS : volume S≠⊤ := by dsimp [S]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hvS
  let F (t : ℝ) := |f (groupAdvance s ha hA t v x)-f (groupAdvance s ha hA t w x)|
  let G (t : ℝ) := η+E.indicator (fun _=>2*M) t
  have hFg : Measurable F := by
    have H (z : clockGroup s) : Measurable (fun t : ℝ=>f (groupAdvance s ha hA t z x)) :=
      hf.comp ((measurable_joint_groupAdvance s hs ha hA).comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : ℝ=> (z,x))))
    exact continuous_abs.measurable.comp ((H v).sub (H w))
  have hFb (t : ℝ) : F t≤2*M := by
    have h := abs_sub_le (f (groupAdvance s ha hA t v x)) 0 (f (groupAdvance s ha hA t w x))
    simp only [sub_zero,zero_sub,abs_neg] at h
    rw [two_mul]
    exact h.trans (add_le_add (hfB _) (hfB _))
  have hFi : Integrable F ρ := Integrable.of_bound hFg.aestronglyMeasurable _ <|
    Filter.Eventually.of_forall fun t=>by simpa [Real.norm_eq_abs,F] using hFb t
  have hGi : Integrable G ρ := (integrable_const η).add ((integrable_const _).indicator hE)
  have hFG : (∫ t,F t ∂ρ) ≤ ∫ t,G t ∂ρ := by
    apply integral_mono_ae hFi hGi
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
    by_cases he : t∈E
    · dsimp [G]
      rw [Set.indicator_of_mem he]
      linarith [hFb t]
    · have hgap := groupAdvance_gap_on_match s ha hA x v w T t ht he
      dsimp [G]
      rw [Set.indicator_of_notMem he,add_zero]
      exact hfω t ht hgap
  have hvol : (volume E).toReal≤((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|) := by
    have hR := volume_exceptional_le s ha hA x v w hv T N hN
    have hfin : (↑(N+1) : ℝ≥0∞)*(∑ i,ENNReal.ofReal |delay s i v-delay s i w|)≠⊤ := by
      exact ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr fun i _=>ENNReal.ofReal_ne_top)
    have H := ENNReal.toReal_mono hfin hR
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one,
      ENNReal.toReal_sum (fun i _=>ENNReal.ofReal_ne_top),ENNReal.toReal_ofReal (abs_nonneg _)] using H
  have hInt : (∫ t,G t ∂ρ)=η*T+(2*M)*(volume E).toReal := by
    unfold G
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE),
      integral_indicator hE,integral_const,setIntegral_const]
    change (ρ Set.univ).toReal*η+(ρ E).toReal*(2*M)=_
    rw [Measure.restrict_apply_univ,Measure.restrict_apply hE,Set.inter_eq_left.mpr hES]
    dsimp [S]
    rw [Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT]
    ring
  exact hFG.trans (hInt.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hvol (by positivity : 0≤2*M)]))

end MultiplicativeConvolutions.ClockCoupledTimeIntegral
