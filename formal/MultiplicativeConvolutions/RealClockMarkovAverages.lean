import MultiplicativeConvolutions.AveragedClockCoupling
import MultiplicativeConvolutions.ClockExpectationSemigroup

/-! Real expectation and stationarity for bounded nonnegative clock
observables, connecting the actual signed process to time averaging. -/
noncomputable section
namespace MultiplicativeConvolutions.RealClockMarkovAverages

open Filter MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.ClockExpectationSemigroup
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}
variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
variable (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

theorem expectENN_bounded (t : ℝ) (f : clockGroup s→ℝ) (v : clockGroup s)
    (M : ℝ) (hf : ∀ z,f z≤M) :
    expect s ha hA μ t (fun z=>ENNReal.ofReal (f z)) v≤ENNReal.ofReal M := by
  unfold expect
  exact (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (hf _)).trans_eq (by simp)

theorem expectReal_eq_toReal (hs : ∀ i j,0 < |s i j|) (t : ℝ) (f : clockGroup s→ℝ) (v : clockGroup s)
    (hf : Measurable f) (h0 : ∀ z,0≤f z) :
    expectReal s ha hA μ t f v=(expect s ha hA μ t (fun z=>ENNReal.ofReal (f z)) v).toReal := by
  unfold expectReal expect
  have h : Measurable (fun x : Path n=> f (groupAdvance s ha hA t v x)) := by
    exact hf.comp ((measurable_joint_groupAdvance s hs ha hA).comp
      ((measurable_const : Measurable (fun _ : Path n=>t)).prodMk (measurable_const.prodMk measurable_id)))
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _=>h0 _) h.aestronglyMeasurable

theorem measurable_expectReal (hs : ∀ i j,0 < |s i j|) (f : clockGroup s→ℝ)
    (hf : Measurable f) (h0 : ∀ z,0≤f z) :
    Measurable (fun p : ℝ×clockGroup s=>expectReal s ha hA μ p.1 f p.2) := by
  simp_rw [expectReal_eq_toReal s ha hA μ hs _ f _ hf h0]
  exact ENNReal.measurable_toReal.comp (measurable_joint_expect s ha hA μ hs _ hf.ennreal_ofReal)

theorem expectReal_in_band (hs : ∀ i j,0 < |s i j|) (t : ℝ) (f : clockGroup s→ℝ)
    (v : clockGroup s) (hf : Measurable f) (h0 : ∀ z,0≤f z) {M : ℝ}
    (hM : 0≤M) (hB : ∀ z,f z≤M) : 0≤expectReal s ha hA μ t f v ∧ expectReal s ha hA μ t f v≤M := by
  rw [expectReal_eq_toReal s ha hA μ hs t f v hf h0]
  exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (expectENN_bounded s ha hA μ t f v M hB)).trans_eq (ENNReal.toReal_ofReal hM)⟩

variable [∀ i,NeZero (n i)]

theorem expectReal_semigroup (hs : ∀ i j,0 < |s i j|) (t : ℝ) {b : ℝ} (hb : 0≤b)
    (f : clockGroup s→ℝ) (hf : Measurable f) (h0 : ∀ z,0≤f z) (M : ℝ) (hB : ∀ z,f z≤M)
    (v : clockGroup s) :
    expectReal s ha hA μ (t+b) f v=expectReal s ha hA μ t (expectReal s ha hA μ b f) v := by
  have hmeas : Measurable (expectReal s ha hA μ b f) :=
    (measurable_expectReal s ha hA μ hs f hf h0).comp (measurable_const.prodMk measurable_id)
  have hp (z : clockGroup s) : 0≤expectReal s ha hA μ b f z := by
    rw [expectReal_eq_toReal s ha hA μ hs b f z hf h0]
    exact ENNReal.toReal_nonneg
  rw [expectReal_eq_toReal s ha hA μ hs _ _ _ hf h0,
    expectReal_eq_toReal s ha hA μ hs _ _ _ hmeas hp,
    expect_semigroup s ha hA μ hs t hb _ hf.ennreal_ofReal]
  congr 1
  congr 1
  funext z
  rw [expectReal_eq_toReal s ha hA μ hs b f z hf h0]
  exact (ENNReal.ofReal_toReal ((expectENN_bounded s ha hA μ b f z M hB).trans_lt ENNReal.ofReal_lt_top).ne).symm

omit [∀ i,NeZero (n i)] in
theorem expectReal_stationary (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (t : ℝ) (ht : 0≤t)
    (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    (f : clockGroup s→ℝ) (hf : Measurable f) (h0 : ∀ z,0≤f z) (M : ℝ) (hB : ∀ z,f z≤M) :
    (∫ v,expectReal s ha hA μ t f v ∂normalized s p U)=∫ v,f v ∂normalized s p U := by
  have hmeas : Measurable (expectReal s ha hA μ t f) :=
    (measurable_expectReal s ha hA μ hs f hf h0).comp (measurable_const.prodMk measurable_id)
  have hp0 (z : clockGroup s) : 0≤expectReal s ha hA μ t f z := by
    rw [expectReal_eq_toReal s ha hA μ hs t f z hf h0]
    exact ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp0) hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable]
  congr 1
  calc
    _ = ∫⁻ v,expect s ha hA μ t (fun z=>ENNReal.ofReal (f z)) v ∂normalized s p U := by
      apply lintegral_congr
      intro v
      rw [expectReal_eq_toReal s ha hA μ hs t f v hf h0]
      exact ENNReal.ofReal_toReal ((expectENN_bounded s ha hA μ t f v M hB).trans_lt ENNReal.ofReal_lt_top).ne
    _ = _ := expect_stationary s ha hA μ hs p hp hp1 hμ t ht U _ hf.ennreal_ofReal

end MultiplicativeConvolutions.RealClockMarkovAverages
