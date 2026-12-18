import ConditionalPowers.EntropyLower
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! A genuine finite entropy is continuous under almost-sure label
stabilization. The same conclusion holds after averaging over a
measurable external shift with a fixed finite label alphabet. -/
noncomputable section
namespace ConditionalPowers.ShiftedEntropy
open MeasureTheory Set Filter Real Topology EntropyFromLabels MeasureLabelEntropy
open scoped ENNReal
variable {X S I : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Fintype I] in
theorem label_probability_stable (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ→X→I) (g : X→I) (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ,∀ᶠ n in atTop,f n x=g x) (i : I) :
    Tendsto (fun n=>labelProbability μ (f n) i) atTop (𝓝 (labelProbability μ g i)) := by
  let G (k : X→I) := (k⁻¹' {i}).indicator (1 : X→ℝ)
  have hMeas (k : X→I) (hk : Measurable k) : Measurable (G k) :=
    measurable_const.indicator (hk (measurableSet_singleton i))
  have hI (k : X→I) (hk : Measurable k) :
      (∫ x,G k x ∂μ)=labelProbability μ k i :=
    integral_indicator_one (hk (measurableSet_singleton i))
  have hb (n : ℕ) : ∀ᵐ x ∂μ,‖G (f n) x‖≤(1:ℝ) := by
    refine ae_of_all _ fun x=>?_
    by_cases hx : f n x=i <;> simp [G,hx]
  have ht : ∀ᵐ x ∂μ,Tendsto (fun n=>G (f n) x) atTop (𝓝 (G g x)) := by
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    classical
    change (if g x=i then (1:ℝ) else 0)=(if f n x=i then 1 else 0)
    rw [hn]
  simpa only [hI g hg,hI _ (hf _)] using
    tendsto_integral_of_dominated_convergence (fun _ : X=>(1:ℝ))
      (fun n=>(hMeas _ (hf n)).aestronglyMeasurable) (integrable_const _) hb ht

theorem entropy_stable (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ→X→I) (g : X→I) (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ,∀ᶠ n in atTop,f n x=g x) :
    Tendsto (fun n=>∑ i,sh (labelProbability μ (f n) i)) atTop
      (𝓝 (∑ i,sh (labelProbability μ g i))) := by
  have hSh : Continuous sh := continuous_negMulLog
  exact tendsto_finset_sum _ (fun i _=>(hSh.continuousAt.tendsto.comp
    (label_probability_stable μ f g hf hg h i)))

omit [Fintype I] in
theorem measured_shifted_probability (μ : Measure X) [SFinite μ]
    (F : S×X→I) (hF : Measurable F) (i : I) :
    Measurable (fun s=>labelProbability μ (fun x=>F (s,x)) i) := by
  let H : S×X→ℝ := (F⁻¹' {i}).indicator 1
  have hH : Measurable H := measurable_const.indicator (hF (measurableSet_singleton i))
  have hh (s : S) : (∫ x,H (s,x) ∂μ)=labelProbability μ (fun x=>F (s,x)) i := by
    have hm : Measurable (fun x=>F (s,x)) := hF.comp (measurable_const.prodMk measurable_id)
    exact integral_indicator_one (hm (measurableSet_singleton i))
  simpa only [hh] using (hH.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem average_shifted_entropy_stable [Nonempty I]
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : Measure S) [IsFiniteMeasure σ]
    (F : ℕ→S×X→I) (G : S×X→I)
    (hF : ∀ n,Measurable (F n)) (hG : Measurable G)
    (h : ∀ᵐ p ∂σ.prod μ,∀ᶠ n in atTop,F n p=G p) :
    Tendsto (fun n=>∫ s,(∑ i,sh (labelProbability μ (fun x=>F n (s,x)) i)) ∂σ)
      atTop (𝓝 (∫ s,(∑ i,sh (labelProbability μ (fun x=>G (s,x)) i)) ∂σ)) := by
  let Cost (A : S×X→I) (s : S) := ∑ i,sh (labelProbability μ (fun x=>A (s,x)) i)
  let B := log (Fintype.card I:ℝ)
  have hb (A : S×X→I) (hM : Measurable A) (s : S) : ‖Cost A s‖≤B := by
    let f (x : X) := A (s,x)
    have hf : Measurable f := hM.comp (measurable_const.prodMk measurable_id)
    let p := labelProbability μ f
    have hp (i : I) : 0≤p i := ENNReal.toReal_nonneg
    have hP : ∑ i,p i=1 := by
      simpa only [p,labelProbability,Set.univ_inter,probReal_univ] using
        sum_measured_fibers μ f hf univ MeasurableSet.univ
    have hi (i : I) : p i≤1 := hP ▸ Finset.single_le_sum (fun j _=>hp j) (Finset.mem_univ i)
    have hCost : 0≤Cost A s := Finset.sum_nonneg (fun i _=>sh_nonneg _ (hp i) (hi i))
    rw [Real.norm_of_nonneg hCost]
    exact support_entropy p hp hP Finset.univ (by simp) (by positivity) (by simp)
  have hMem (A : S×X→I) (hM : Measurable A) : Measurable (Cost A) := by
    have hSh : Continuous sh := continuous_negMulLog
    exact Finset.measurable_sum _ (fun i _=>hSh.measurable.comp (measured_shifted_probability μ A hM i))
  have hA := Measure.ae_ae_of_ae_prod h
  have hLim : ∀ᵐ s ∂σ,Tendsto (fun n=>Cost (F n) s) atTop (𝓝 (Cost G s)) :=
    hA.mono fun s hs=>entropy_stable μ (fun n x=>F n (s,x)) (fun x=>G (s,x))
      (fun n=>(hF n).comp (measurable_const.prodMk measurable_id))
      (hG.comp (measurable_const.prodMk measurable_id)) hs
  exact tendsto_integral_of_dominated_convergence (fun _=>B)
    (fun n=>(hMem (F n) (hF n)).aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_of_all _ (hb (F n) (hF n))) hLim

section Grid
open EntropyLower
variable {J P : Type*} [Fintype J] [DecidableEq J] [TopologicalSpace P] [FrechetUrysohnSpace P]

theorem floor_stable_away_from_boundaries (f : ℕ→ℝ) (x : ℝ)
    (hx : ∀ m : ℤ,x≠m) (ht : Tendsto f atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ⌊f n⌋=⌊x⌋ := by
  have h₁ : (⌊x⌋:ℝ)<x := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hx _))
  have h₂ : x<(⌊x⌋:ℝ)+1 := Int.lt_floor_add_one _
  filter_upwards [ht.eventually_const_lt h₁,ht.eventually_lt_const h₂] with n hn hN
  exact Int.floor_eq_iff.mpr ⟨hn.le,hN⟩

def shiftedGrid (L : ℕ) (F : X→J→ℝ) (p : (J→ℝ)×X) : J→Grid L :=
  fun j=>clippedGrid L (F p.2 j+p.1 j)

omit [Fintype J] [DecidableEq J] in
theorem shiftedGrid_measurable (L : ℕ) (F : X→J→ℝ) (hf : Measurable F) :
    Measurable (shiftedGrid L F) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  have h : Measurable (fun p : (J→ℝ)×X=>⌊F p.2 j+p.1 j⌋) :=
    Int.measurable_floor.comp
      (((measurable_pi_apply j).comp (hf.comp measurable_snd)).add
        ((measurable_pi_apply j).comp measurable_fst))
  exact measurable_const.max (measurable_const.min h)

/-- The actual coordinatewise shifted grid makes its fixed-scale
averaged entropy continuous on a common finite label alphabet. The
shift law only needs atomless coordinate marginals; in particular
the coordinates themselves need not be independent. -/
theorem shifted_grid_entropy_continuous
    (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : Measure (J→ℝ)) [IsFiniteMeasure σ]
    (hσ : ∀ j t, σ {s : J→ℝ | s j=t}=0)
    (L : ℕ) (F : P→X→J→ℝ) (hMeas : ∀ v,Measurable (F v))
    (hCont : ∀ x j,Continuous (fun v=>F v x j)) :
    Continuous (fun v=>∫ s,(∑ i,sh (labelProbability μ (fun x=>shiftedGrid L (F v) (s,x)) i)) ∂σ) := by
  classical
  letI : Nonempty (J→Grid L) := ⟨fun _=>clippedGrid L 0⟩
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  let Good (p : (J→ℝ)×X) := ∀ j (m : ℤ),F v p.2 j+p.1 j ≠ (m:ℝ)
  have hGood : MeasurableSet {p | Good p} := by
    have he : {p | Good p}=⋂ j,⋂ m : ℤ,{p : (J→ℝ)×X | F v p.2 j+p.1 j≠(m:ℝ)} := by
      ext p
      simp only [Good,Set.mem_setOf_eq,Set.mem_iInter]
    rw [he]
    refine MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun m=>?_))
    have hM : Measurable (fun p : (J→ℝ)×X=>F v p.2 j+p.1 j) :=
      ((measurable_pi_apply j).comp ((hMeas v).comp measurable_snd)).add
        ((measurable_pi_apply j).comp measurable_fst)
    exact (measurableSet_eq_fun hM measurable_const).compl
  have hX : ∀ᵐ x ∂μ,∀ᵐ s ∂σ,Good (s,x) := by
    refine ae_of_all _ fun x=>?_
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro m
    apply ae_iff.mpr
    refine measure_mono_null ?_ (hσ j ((m:ℝ)-F v x j))
    intro s hs
    change s j=(m:ℝ)-F v x j
    have he : F v x j+s j=(m:ℝ) := by
      have h' : ¬(F v x j+s j≠(m:ℝ)) := hs
      exact not_not.mp h'
    linarith
  have hAs : ∀ᵐ s ∂σ,∀ᵐ x ∂μ,Good (s,x) := (Measure.ae_ae_comm hGood).mpr hX
  have hAP : ∀ᵐ p ∂σ.prod μ, Good p :=
    (Measure.ae_prod_iff_ae_ae hGood).mpr hAs
  apply average_shifted_entropy_stable μ σ (fun n=>shiftedGrid L (F (u n))) (shiftedGrid L (F v))
    (fun n=>shiftedGrid_measurable L _ (hMeas (u n))) (shiftedGrid_measurable L _ (hMeas v))
  filter_upwards [hAP] with p hp
  have ht (j : J) : Tendsto (fun n=>F (u n) p.2 j+p.1 j) atTop (𝓝 (F v p.2 j+p.1 j)) :=
    ((hCont p.2 j).continuousAt.tendsto.comp hu).add_const _
  have hh (j : J) : ∀ᶠ n in atTop,
      ⌊F (u n) p.2 j+p.1 j⌋=⌊F v p.2 j+p.1 j⌋ :=
    floor_stable_away_from_boundaries _ _ (hp j) (ht j)
  filter_upwards [eventually_all.mpr hh] with n hn
  funext j
  apply Subtype.ext
  simp only [shiftedGrid,clippedGrid,hn j]

end Grid

#print axioms label_probability_stable
#print axioms entropy_stable
#print axioms measured_shifted_probability
#print axioms average_shifted_entropy_stable
#print axioms shifted_grid_entropy_continuous
end ConditionalPowers.ShiftedEntropy
