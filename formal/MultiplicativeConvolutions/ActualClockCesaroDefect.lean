import MultiplicativeConvolutions.RealClockMarkovAverages
import MultiplicativeConvolutions.CesaroShiftDefect

/-! The continuous-time mean of the actual signed clock is asymptotically
invariant under every fixed positive-time transition. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualClockCesaroDefect

open Filter MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.CesaroShiftDefect
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical BigOperators Interval
variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
variable (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

theorem expect_average_shift (hs : ∀ i j,0 < |s i j|) {T : ℝ}
    (b : ℝ) (v : clockGroup s) (f : clockGroup s→ℝ) (hf : Measurable f) (h0 : ∀ z,0≤f z)
    (M : ℝ) (hM : 0≤M) (hB : ∀ z,f z≤M) :
    expectReal s ha hA μ b (averageReal s ha hA μ T f) v =
      (∫ t in Icc (0:ℝ) T,expectReal s ha hA μ (t+b) f v)/T := by
  let P := Measure.pi (fun i=>law (μ i))
  let R := volume.restrict (Icc (0:ℝ) T)
  have hr : volume (Icc (0:ℝ) T)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr hr
  let F (p : ℝ×Path n) := expectReal s ha hA μ p.1 f (groupAdvance s ha hA b v p.2)
  have ht : Measurable (fun x : Path n=>groupAdvance s ha hA b v x) :=
    (measurable_joint_groupAdvance s hs ha hA).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hF : Measurable F :=
    (measurable_expectReal s ha hA μ hs f hf h0).comp (measurable_fst.prodMk (ht.comp measurable_snd))
  have hFi : Integrable F (R.prod P) := Integrable.of_bound hF.aestronglyMeasurable M <|
    Filter.Eventually.of_forall fun p=>by
      have h := expectReal_in_band s ha hA μ hs p.1 f (groupAdvance s ha hA b v p.2) hf h0 hM hB
      change |expectReal s ha hA μ p.1 f (groupAdvance s ha hA b v p.2)|≤M
      rw [abs_of_nonneg h.1]; exact h.2
  change (∫ x,(∫ t,F (t,x) ∂R)/T ∂P) = _
  rw [integral_div,←integral_prod_symm _ hFi,integral_prod _ hFi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
  change expectReal s ha hA μ b (expectReal s ha hA μ t f) v=_
  rw [←expectReal_semigroup s ha hA μ hs b ht.1 f hf h0 M hB,add_comm]

theorem clock_average_defect (hs : ∀ i j,0 < |s i j|) {T : ℝ} (hT : 0<T)
    {b : ℝ} (hb : 0≤b) (v : clockGroup s) (f : clockGroup s→ℝ) (hf : Measurable f)
    (h0 : ∀ z,0≤f z) (M : ℝ) (hM : 0≤M) (hB : ∀ z,f z≤M) :
    |expectReal s ha hA μ b (averageReal s ha hA μ T f) v-averageReal s ha hA μ T f v|≤2*M*b/T := by
  rw [expect_average_shift s ha hA μ hs b v f hf h0 M hM hB,averageReal]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hT.le,←intervalIntegral.integral_of_le hT.le]
  have he : Measurable (fun t : ℝ=>expectReal s ha hA μ t f v) :=
    (measurable_expectReal s ha hA μ hs f hf h0).comp (measurable_id.prodMk measurable_const)
  apply interval_average_shift _ he M _ hT hb
  intro t
  have h := expectReal_in_band s ha hA μ hs t f v hf h0 hM hB
  rw [abs_of_nonneg h.1]; exact h.2

end MultiplicativeConvolutions.ActualClockCesaroDefect
