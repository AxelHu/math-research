import MultiplicativeConvolutions.OriginalStoppedKeyFiltration
import MultiplicativeConvolutions.StoppedMarkedTailLaw

/-! Conditional expectation of a bounded next-stop reading under the
actual stopped-key filtration equals its fresh-tail average. No
independence of replacement histories is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalStoppedConditionalMean

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentShiftedCuts
open MultiplicativeConvolutions.OriginalStoppedKeyFiltration
open MultiplicativeConvolutions.StoppedMarkedTailLaw
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal ProbabilityTheory

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (s : ∀ i,Fin (n i)→ℝ) {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (c : State I) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

theorem advance_measurable_given_key (t : ℝ) :
    Measurable[stopSigma s hδ hD c t] (advance s hδ hD t c) := by
  let F (w : keys (δ:=δ) (n:=n) c t) := advance s hδ hD t c (fun i=>extend (w i))
  have hF : @Measurable _ _ ⊤ inferInstance F := fun _ _=>trivial
  have hEq : advance s hδ hD t c=F ∘ key s hδ hD c t := by
    funext x
    have hx := key_spec s hδ hD c t x
    exact (same_state_on_key s hδ hD t c hx.1 hx.2).1
  rw [hEq]
  exact hF.comp (Measurable.of_comap_le le_rfl)

abbrev pathLaw := Measure.pi (fun i=>law (μ i))

theorem next_stop_conditional_mean (t : ℝ) (f : State I×Path n→ℝ) (hf : Measurable f) (M : ℝ)
    (h₀ : ∀ z,0≤f z) (hM : ∀ z,f z≤M) :
    let Q := pathLaw μ
    let Z x := f (advance s hδ hD t c x,unused s hδ hD t c x)
    let A x := ∫ y,f (advance s hδ hD t c x,y) ∂Q
    Q[Z|stopSigma s hδ hD c t] =ᵐ[Q] A := by
  intro Q Z A
  let mx : MeasurableSpace (Path n) := inferInstance
  let S := stopSigma s hδ hD c t
  letI : MeasurableSpace (Path n) := mx
  have hSm : S ≤ mx :=
    (key_measurable s hδ hD c t).comap_le
  have hZM : Measurable Z := hf.comp ((measurable_advance s hδ hD t).comp
    (measurable_const.prodMk measurable_id) |>.prodMk ((measurable_unused s hδ hD t).comp
      (measurable_const.prodMk measurable_id)))
  have hZI : Integrable Z Q := Integrable.of_bound hZM.aestronglyMeasurable M
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (h₀ _)]; exact hM _)
  have hAM : Measurable[S] A :=
    hf.stronglyMeasurable.integral_prod_right'.measurable.comp (advance_measurable_given_key s hδ hD c t)
  have hBand (x : Path n) : 0≤A x ∧ A x≤M := by
    have hI : Integrable (fun y=>f (advance s hδ hD t c x,y)) Q :=
      Integrable.of_bound (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (h₀ _)]; exact hM _)
    refine ⟨integral_nonneg_of_ae (Eventually.of_forall fun _=>h₀ _),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono hI (integrable_const M) (fun y=>hM (advance s hδ hD t c x,y)))
  have hAI : Integrable A Q :=
    Integrable.of_bound ((hAM.mono hSm le_rfl).aestronglyMeasurable) M
      (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hBand x).1]; exact (hBand x).2)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hSm hZI (fun _ _ _=>hAI.integrableOn)
    _ hAM.aestronglyMeasurable
  intro E hE _
  change MeasurableSet[MeasurableSpace.comap (key s hδ hD c t) ⊤] E at hE
  obtain ⟨T,hT,rfl⟩ := hE
  let F (v : keys (δ:=δ) (n:=n) c t ×(State I×Path n)) :=
    if v.1∈T then ENNReal.ofReal (f v.2) else 0
  letI : MeasurableSpace (keys (δ:=δ) (n:=n) c t) := ⊤
  have hF : Measurable F :=
    Measurable.ite (measurable_fst (show MeasurableSet T from hT))
      (hf.ennreal_ofReal.comp measurable_snd) measurable_const
  have hMark (w) (hw : w∈shiftedGoodKeys s hδ hD t c (cap (δ:=δ) c t)) (x) (hx : x∈stopCell w) :
      key s hδ hD c t x=key s hδ hD c t (fun i=>extend (w i)) := by
    have h := key_eq_of_mem s hδ hD c t hw hx
    refine h.trans (key_eq_of_mem s hδ hD c t hw ?_).symm
    intro i _
    apply (mem_cell_iff (w i).2 (extend (w i))).mpr
    intro j
    exact dif_pos j.isLt
  have h := actual_marked_state_and_tail s hδ hD μ t c _ (cap_bound hδ c t)
    (key s hδ hD c t) hMark F hF
  let L := key s hδ hD c t ⁻¹' T
  have hL : MeasurableSet L := (key_measurable s hδ hD c t) hT
  have h₁ : (fun x=>F (key s hδ hD c t x,advance s hδ hD t c x,unused s hδ hD t c x)) =
      L.indicator (fun x=>ENNReal.ofReal (Z x)) := by
    funext x
    rfl
  have h₂ : (fun x=>∫⁻ y,F (key s hδ hD c t x,advance s hδ hD t c x,y) ∂Q)=
      L.indicator (fun x=>ENNReal.ofReal (A x)) := by
    funext x
    by_cases hx : x∈L
    · rw [indicator_of_mem hx]
      have hx' : key s hδ hD c t x∈T := hx
      simp only [F,if_pos hx']
      unfold A
      have hEq : (∫ y,f (advance s hδ hD t c x,y) ∂Q)=
          (∫⁻ y,ENNReal.ofReal (f (advance s hδ hD t c x,y)) ∂Q).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>h₀ _)
          (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [hEq]
      symm
      apply ENNReal.ofReal_toReal
      apply ne_of_lt
      calc
        _ ≤ ENNReal.ofReal M :=
          (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hM _))).trans_eq (by simp [Q])
        _ < ∞ := ENNReal.ofReal_lt_top
    · rw [indicator_of_notMem hx]
      have hx' : key s hδ hD c t x∉T := hx
      simp only [F,if_neg hx',lintegral_zero]
  change (∫⁻ x,F (key s hδ hD c t x,advance s hδ hD t c x,unused s hδ hD t c x) ∂Q)=
    (∫⁻ x,∫⁻ y,F (key s hδ hD c t x,advance s hδ hD t c x,y) ∂Q ∂Q) at h
  rw [h₁,h₂,lintegral_indicator hL,lintegral_indicator hL] at h
  change (∫ x in L,A x ∂Q)=(∫ x in L,Z x ∂Q)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>(hBand x).1) hAI.restrict.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>h₀ _) hZI.restrict.aestronglyMeasurable,h]

end MultiplicativeConvolutions.OriginalStoppedConditionalMean
