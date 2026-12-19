import MultiplicativeConvolutions.ClockCoupledTimeIntegral
import MultiplicativeConvolutions.ClockExpectationSemigroup
import Mathlib.MeasureTheory.Integral.Prod

/-! Swap the actual time and Bernoulli-path integrals and obtain the
continuous-time averaged coupling inequality. -/
noncomputable section
namespace MultiplicativeConvolutions.AveragedClockCoupling

open Filter MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.ClockCoupledTimeIntegral
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}
variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
variable (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

def expectReal (t : ℝ) (f : clockGroup s→ℝ) (v : clockGroup s) : ℝ :=
  ∫ x,f (groupAdvance s ha hA t v x) ∂Measure.pi (fun i=>law (μ i))

def averageReal (T : ℝ) (f : clockGroup s→ℝ) (v : clockGroup s) : ℝ :=
  (∫ t in Icc 0 T,expectReal s ha hA μ t f v)/T

theorem averaged_time_coupling (hs : ∀ i j,0 < |s i j|) (v w : clockGroup s)
    (hv : ∀ i,0≤delay s i v) {T : ℝ} (hT : 0<T) (N : ℕ) (hN : T≤(N:ℝ)*a)
    (f : clockGroup s→ℝ) (hf : Measurable f) {M η : ℝ} (hM : 0≤M) (hη : 0≤η)
    (hfB : ∀ y,|f y|≤M)
    (hfω : ∀ x t, t∈Icc (0:ℝ) T→groupAdvance s ha hA t v x-groupAdvance s ha hA t w x=v-w→
      |f (groupAdvance s ha hA t v x)-f (groupAdvance s ha hA t w x)|≤η) :
    |averageReal s ha hA μ T f v-averageReal s ha hA μ T f w|≤
      η+((2*M)*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|))/T := by
  let ρ := volume.restrict (Icc (0:ℝ) T)
  let P := Measure.pi (fun i=>law (μ i))
  have hR : volume (Icc (0:ℝ) T)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hR
  let F (z : clockGroup s) (p : ℝ×Path n) := f (groupAdvance s ha hA p.1 z p.2)
  have hF (z : clockGroup s) : Measurable (F z) :=
    hf.comp ((measurable_joint_groupAdvance s hs ha hA).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hFi (z : clockGroup s) : Integrable (F z) (ρ.prod P) :=
    Integrable.of_bound (hF z).aestronglyMeasurable M (Filter.Eventually.of_forall fun y=>hfB _)
  let D (p : ℝ×Path n) := F v p-F w p
  have hD : Integrable D (ρ.prod P) := (hFi v).sub (hFi w)
  have heq (z : clockGroup s) :
      (∫ t,expectReal s ha hA μ t f z ∂ρ)=∫ y,F z y ∂ρ.prod P :=
    (integral_prod _ (hFi z)).symm
  have hb : (∫ y,|D y| ∂ρ.prod P) ≤
      η*T+(2*M)*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|) := by
    rw [integral_prod_symm _ hD.abs]
    have H (x : Path n) : (∫ t,|D (t,x)| ∂ρ)≤
        η*T+(2*M)*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|) :=
      path_time_coupling_integral s hs ha hA x v w hv T hT.le N hN f hf hM hη hfB (hfω x)
    refine (integral_mono_ae hD.abs.integral_prod_right (integrable_const _)
      (Filter.Eventually.of_forall H)).trans_eq ?_
    simp [integral_const]
  unfold averageReal
  change |(∫ t,expectReal s ha hA μ t f v ∂ρ)/T-
    (∫ t,expectReal s ha hA μ t f w ∂ρ)/T|≤_
  rw [heq,heq,←sub_div,abs_div,abs_of_pos hT,←integral_sub (hFi v) (hFi w)]
  have hx : |∫ y,D y ∂ρ.prod P|≤
      η*T+(2*M)*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|) :=
    (abs_integral_le_integral_abs (f:=D)).trans hb
  change |∫ y,D y ∂ρ.prod P|/T≤_
  refine ((div_le_div_iff_of_pos_right hT).mpr hx).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hT.ne']

end MultiplicativeConvolutions.AveragedClockCoupling
