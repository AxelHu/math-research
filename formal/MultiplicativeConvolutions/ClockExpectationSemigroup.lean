import MultiplicativeConvolutions.JointClockMeasurability

/-! The actual signed clock expectations, jointly measurable in elapsed
time and state, with the true semigroup identity and its Haar probability
stationarity. This does not impose a Feller condition at clock jumps. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockExpectationSemigroup

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.RenewalMarkovLaw
open MultiplicativeConvolutions.ActualPhysicalStationarity
open scoped Classical ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ}

def extendObservable (s : ∀ i,Fin (n i)→ℝ) (f : clockGroup s→ℝ≥0∞) (c : State I) : ℝ≥0∞ :=
  if h : decodeState c∈clockGroup s then f ⟨decodeState c,h⟩ else 0

theorem measurable_extendObservable (s : ∀ i,Fin (n i)→ℝ) (f : clockGroup s→ℝ≥0∞)
    (hf : Measurable f) : Measurable (extendObservable s f) :=
  (Measurable.dite hf measurable_const (isClosed_clockGroup s).measurableSet).comp measurable_decodeState

omit [Fintype I] in
theorem extendObservable_embed (s : ∀ i,Fin (n i)→ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) :
    extendObservable s f (embedState v.val)=f v := by
  unfold extendObservable
  rw [decode_embed]
  exact dif_pos v.property

variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

def expect (t : ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) : ℝ≥0∞ :=
  ∫⁻ x, f (groupAdvance s ha hA t v x) ∂Measure.pi (fun i=>law (μ i))


theorem expect_eq_physical (hs : ∀ i j,0 < |s i j|) (t : ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) :
    expect s ha hA μ t f v =
      ∫⁻ x, extendObservable s f (advance s ha hA t (embedState v.val) x) ∂Measure.pi (fun i=>law (μ i)) := by
  unfold expect
  apply lintegral_congr
  intro x
  rw [←embed_groupAdvance s hs ha hA,extendObservable_embed]

theorem measurable_joint_expect (hs : ∀ i j,0 < |s i j|) (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : ℝ×clockGroup s=>expect s ha hA μ p.1 f p.2) := by
  apply Measurable.lintegral_prod_right
  have hp : Measurable (fun p : (ℝ×clockGroup s)×Path n=>(p.1.1,p.1.2,p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact hf.comp ((measurable_joint_groupAdvance s hs ha hA).comp hp)

variable [∀ i,NeZero (n i)]

theorem expect_semigroup (hs : ∀ i j,0 < |s i j|) (t : ℝ) {b : ℝ} (hb : 0≤b)
    (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) (v : clockGroup s) :
    expect s ha hA μ (t+b) f v =
      expect s ha hA μ t (expect s ha hA μ b f) v := by
  rw [expect_eq_physical s ha hA μ hs]
  rw [actual_markov_semigroup s ha hA μ t hb _ _ (measurable_extendObservable s f hf)]
  unfold expect
  apply lintegral_congr
  intro x
  rw [←embed_groupAdvance s hs ha hA]
  apply lintegral_congr
  intro y
  rw [←embed_groupAdvance s hs ha hA,extendObservable_embed]

omit [∀ i,NeZero (n i)] in
theorem expect_stationary (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (t : ℝ) (ht : 0≤t)
    (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v,expect s ha hA μ t f v ∂normalized s p U)=∫⁻ v,f v ∂normalized s p U := by
  simp_rw [expect_eq_physical s ha hA μ hs]
  rw [original_physical_stationarity s hs p μ hp hp1 hμ ha hA t ht U _ (measurable_extendObservable s f hf)]
  simp_rw [extendObservable_embed]

end MultiplicativeConvolutions.ClockExpectationSemigroup
