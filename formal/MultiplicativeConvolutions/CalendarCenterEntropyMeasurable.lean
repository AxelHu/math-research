import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.ActualFiniteInformationMeasurable
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Joint measurability and the mean lower bound for the finite
stopped-center entropy of the original revealed clock block. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarCenterEntropyMeasurable

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

set_option maxHeartbeats 1100000 in
theorem measurable_centerCalEntropy (t : ℝ) :
    Measurable (fun q : State I×Flat V=>centerCalEntropy P C B μ g e hδ hE t q.1 q.2) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let F (k : I→ℕ) (q : State I×Letters m) := floorWord (radius B t)
    (fun j=>Real.exp t*matrixRead P (centerFromWord C q.1 (pre (X:=fun i=>Fin (m i)) k q.2)) j)
  have hFM (k : I→ℕ) : Measurable (F k) := by
    have hC : Measurable (fun q : State I×Letters m=>centerFromWord C q.1 (pre (X:=fun i=>Fin (m i)) k q.2)) := by
      apply measurable_pi_lambda
      intro i
      exact (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_of_countable (fun w : Prefix k (fun i=>Fin (m i))=>
          wordMap (C i).S (k i) (extendCutWord w i) (C i).center-(C i).center)).comp
          ((measurable_pre (X:=fun i=>Fin (m i)) k).comp measurable_snd))
    exact (measurable_floorWord _).comp <| measurable_pi_lambda _ fun j=>
      measurable_const.mul ((measurable_pi_apply j).comp ((measurable_matrixRead P).comp hC))
  let hcut (q : State I×Flat V) := calCut e hδ hE t (fun i=>(q.1 i).1) q.2
  let G (k : I→ℕ) (q : State I×Flat V) := conditionalGridEntropy κ (F k) q.1 q.2
  have hg (k : I→ℕ) : Measurable (G k) := measurable_conditionalGridEntropy κ (F k) (hFM k)
  have hm : Measurable hcut := measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) t
  change Measurable (fun q : State I×Flat V=>G (hcut q) q)
  intro U hU
  have he : (fun q : State I×Flat V=>G (hcut q) q) ⁻¹' U =
      ⋃ k : I→ℕ,(hcut ⁻¹' {k})∩(G k ⁻¹' U) := by
    ext q
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro h
      exact ⟨hcut q,rfl,h⟩
    · rintro ⟨k,h,hz⟩
      simpa only [h] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun k=>(hm (measurableSet_singleton k)).inter (hg k hU))

set_option maxHeartbeats 700000 in
theorem centerCalEntropy_band (t : ℝ) (c₀ : State I) (c : Flat V) :
    0≤centerCalEntropy P C B μ g e hδ hE t c₀ c ∧
      centerCalEntropy P C B μ g e hδ hE t c₀ c≤logGridSize J B t := by
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let F (w : Prefix k (fun i=>Fin (m i))) :=
    floorWord (radius B t) (fun j=>Real.exp t*matrixRead P (centerFromWord C c₀ w) j)
  have hF : Measurable F := measurable_of_countable _
  let w : Letters m→Prefix k (fun i=>Fin (m i)) := pre k
  have hw : Measurable w := measurable_pre k
  change 0≤obsEntropy κ (F ∘ w) ∧ obsEntropy κ (F ∘ w)≤Real.log (Fintype.card (GridWord J (radius B t)))
  exact ⟨obsEntropy_nonnegative κ (F ∘ w),obsEntropy_le_log κ (F ∘ w) (hF.comp hw)⟩

theorem mean_center_lower (hB : ∀ j,diameterBudget P C j≤B)
    (b s : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (t : ℝ) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) :
    averageEntropy P C B μ g t c₀-centerCost J B≤
      ∫ c,centerCalEntropy P C B μ g e hδ hE t c₀ c ∂calLaw μ g := by
  have hI : Integrable (fun c=>centerCalEntropy P C B μ g e hδ hE t c₀ c) (calLaw μ g) :=
    Integrable.of_bound ((measurable_centerCalEntropy P C B μ g e hδ hE t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (Eventually.of_forall fun c=>by
        have h := centerCalEntropy_band P C B μ g e hδ hE t c₀ c
        rw [Real.norm_of_nonneg h.1]
        exact h.2)
  have hE' := integrable_calendar_entropy P C B μ g (calLaw μ g) t
    (fun c=>(c₀,c)) (measurable_const.prodMk measurable_id)
  have hAE := original_calendar_center_entropy_close P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE t c₀ hc hc₀
  have h := integral_mono_ae (hE'.sub (integrable_const (centerCost J B))) hI
    (hAE.mono (fun c h=>by
      change calEntropy P C B μ g t c₀ c-centerCost J B≤centerCalEntropy P C B μ g e hδ hE t c₀ c
      linarith only [(abs_le.mp h).2]))
  change (∫ c,calEntropy P C B μ g t c₀ c-centerCost J B ∂calLaw μ g)≤_ at h
  have he : (∫ c,calEntropy P C B μ g t c₀ c-centerCost J B ∂calLaw μ g)=
      averageEntropy P C B μ g t c₀-centerCost J B := by
    rw [show (∫ c,calEntropy P C B μ g t c₀ c-centerCost J B ∂calLaw μ g)=
      (∫ c,calEntropy P C B μ g t c₀ c ∂calLaw μ g)-(∫ _ : Flat V,centerCost J B ∂calLaw μ g) from
        integral_sub hE' (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul,averageEntropy]
  rw [he] at h
  exact h

end MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
