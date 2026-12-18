import MultiplicativeConvolutions.HaarStationaryEntropyRate

/-! The original post-cut state and fresh calendar preserve Haar mean
for any bounded nonnegative measurable observable, not just a fixed
grid entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalClockObservableMeans

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (s : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)

omit [∀ i,NeZero (m i)] in
def meanObs (f : State I×Flat V→ℝ) (c₀ : State I) : ℝ := ∫ c,f (c₀,c) ∂calLaw μ g

omit [Fintype I] [∀ i,NeZero (m i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem measurable_meanObs (f : State I×Flat V→ℝ) (hf : Measurable f) :
    Measurable (meanObs μ g f) := hf.stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype I] [∀ i,NeZero (m i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem meanObs_band (f : State I×Flat V→ℝ) (hf : Measurable f) (M : ℝ)
    (h₀ : ∀ p,0≤f p) (hM : ∀ p,f p≤M) (c₀ : State I) :
    0≤meanObs μ g f c₀ ∧ meanObs μ g f c₀≤M := by
  unfold meanObs
  have hI : Integrable (fun c=>f (c₀,c)) (calLaw μ g) :=
    Integrable.of_bound (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun c=>by rw [Real.norm_of_nonneg (h₀ _)]; exact hM _)
  refine ⟨integral_nonneg_of_ae (Eventually.of_forall fun _=>h₀ _),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono hI (integrable_const M) (fun c=>hM (c₀,c)))

include hde hs in
theorem original_fresh_observable_mean (t : ℝ) (c₀ : State I)
    (f : State I×Flat V→ℝ) (hf : Measurable f) (M : ℝ) (h₀ : ∀ q,0≤f q) (hM : ∀ q,f q≤M) :
    (∫ c,f (nextCalState e σ hδ hE t c₀ c,
      rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c) ∂calLaw μ g)=
      ∫ x,meanObs μ g f (advance s hδ hD t c₀ x) ∂Measure.pi (fun i=>law (μ i)) := by
  let F c := (nextCalState e σ hδ hE t c₀ c,rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
  have hF : Measurable F := measurable_nextCalState_and_tail e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t c₀
  have hA : Measurable (fun x : Path m=>advance s hδ hD t c₀ x) :=
    (measurable_advance s hδ hD t).comp (measurable_const.prodMk measurable_id)
  have hL (v : State I) : meanObs μ g f v=(∫⁻ c,ENNReal.ofReal (f (v,c)) ∂calLaw μ g).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>h₀ _)
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun c=>h₀ (F c))
      (hf.comp hF).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x=>(meanObs_band μ g f hf M h₀ hM (advance s hδ hD t c₀ x)).1)
      ((measurable_meanObs μ g f hf).comp hA).aestronglyMeasurable]
  congr 1
  calc
    _ = ∫⁻ x,∫⁻ c,ENNReal.ofReal (f (advance s hδ hD t c₀ x,c)) ∂calLaw μ g
        ∂Measure.pi (fun i=>law (μ i)) :=
      actual_fresh_calendar_averaging μ g s e σ hde hs hδ hD hE t c₀
        (fun p=>ENNReal.ofReal (f p)) hf.ennreal_ofReal
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [hL]
      symm
      apply ENNReal.ofReal_toReal
      apply ne_of_lt
      calc
        _ ≤ ENNReal.ofReal M :=
          (lintegral_mono fun c=>ENNReal.ofReal_le_ofReal (hM _)).trans_eq (by simp)
        _ < ∞ := ENNReal.ofReal_lt_top

variable (hs₀ : ∀ i j,0 < |s i j|) (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j)
    (hp1 : ∀ i,∑ j,p i j=1) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]

include hde hs hs₀ hp hp1 hμ hD in
theorem haar_fresh_observable_mean (t : ℝ) (ht : 0≤t)
    (f : State I×Flat V→ℝ) (hf : Measurable f) (M : ℝ) (h₀ : ∀ q,0≤f q) (hM : ∀ q,f q≤M) :
    (∫ v,∫ c,f (nextCalState e σ hδ hE t (embedState v.val) c,
      rest (calCut e hδ hE t (fun i=>(embedState v.val i).1) c) c) ∂calLaw μ g ∂normalized s p H)=
      ∫ v,meanObs μ g f (embedState v.val) ∂normalized s p H := by
  let F (v : clockGroup s) := meanObs μ g f (embedState v.val)
  have hF : Measurable F := (measurable_meanObs μ g f hf).comp
    (measurable_physical_embed.comp measurable_subtype_coe)
  have hDom (v : clockGroup s) := meanObs_band μ g f hf M h₀ hM (embedState v.val)
  calc
    _ = ∫ v,expectReal s hδ hD μ t F v ∂normalized s p H := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      dsimp only
      rw [original_fresh_observable_mean μ g s e σ hde hs hδ hD hE t (embedState v.val) f hf M h₀ hM]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change meanObs μ g f (advance s hδ hD t (embedState v.val) x)=
        meanObs μ g f (embedState (groupAdvance s hδ hD t v x).val)
      rw [embed_groupAdvance s hs₀ hδ hD]
    _ = _ := expectReal_stationary s hδ hD μ hs₀ p (fun i j=>(hp i j).le) hp1 hμ t ht H F hF
      (fun v=>(hDom v).1) M (fun v=>(hDom v).2)

end MultiplicativeConvolutions.OriginalClockObservableMeans
