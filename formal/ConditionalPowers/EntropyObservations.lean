import ConditionalPowers.EntropyBlock
import ConditionalPowers.MeasureLabelEntropy
import Mathlib.Probability.ConditionalProbability

/-! Coarse, fine, and prefix labels are finite observations of the
same underlying law. Their joint and conditional entropies are
computed from the actual measured intersections. -/
noncomputable section
namespace ConditionalPowers.EntropyObservations
open MeasureTheory Set Finset Real EntropyBlock EntropyFromLabels MeasureLabelEntropy ProbabilityTheory
open scoped ENNReal
variable {X W C F : Type*} [MeasurableSpace X]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

def entropy {I : Type*} [Fintype I] (μ : Measure X) (f : X→I) : ℝ :=
  ∑ i,sh (labelProbability μ f i)

def jointRows {I J : Type*} (μ : Measure X) (f : X→I) (g : X→J) (i : I) (j : J) : ℝ :=
  μ.real (f⁻¹' {i} ∩ g⁻¹' {j})

def conditionalEntropy {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure X) (f : X→I) (g : X→J) : ℝ :=
  ∑ i,rowConditional (jointRows μ f g i)

theorem joint_rows_fst {I J : Type*} [Fintype J] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→I) (g : X→J)
    (hf : Measurable f) (hg : Measurable g) (i : I) :
    (∑ j,jointRows μ f g i j)=labelProbability μ f i :=
  sum_measured_fibers μ g hg _ (hf (measurableSet_singleton i))

theorem joint_rows_snd {I J : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→I) (g : X→J)
    (hf : Measurable f) (hg : Measurable g) (j : J) :
    (∑ i,jointRows μ f g i j)=labelProbability μ g j := by
  unfold jointRows

  simpa only [Set.inter_comm] using sum_measured_fibers μ f hf _ (hg (measurableSet_singleton j))

theorem label_total {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X→I) (hf : Measurable f) :
    ∑ i,labelProbability μ f i=1 := by
  simpa only [labelProbability,Set.univ_inter,probReal_univ] using
    sum_measured_fibers μ f hf univ MeasurableSet.univ

theorem observation_chain
    (μ : Measure X) [IsFiniteMeasure μ] (word : X→W) (coarse : X→C) (fine : X→F)
    (hw : Measurable word) (hc : Measurable coarse) (hf : Measurable fine) :
    entropy μ coarse+conditionalEntropy μ word fine-conditionalEntropy μ word coarse-
      conditionalEntropy μ fine coarse≤entropy μ fine := by
  let p (w : W) (c : C) (f : F) := μ.real ((word⁻¹' {w}∩coarse⁻¹' {c})∩fine⁻¹' {f})
  have hWF (w : W) (f : F) : (∑ c,p w c f)=jointRows μ word fine w f := by
    unfold p jointRows
    simpa only [Set.inter_assoc,Set.inter_left_comm,Set.inter_comm] using
      sum_measured_fibers μ coarse hc _ ((hw (measurableSet_singleton w)).inter (hf (measurableSet_singleton f)))
  have hWC (w : W) (c : C) : (∑ f,p w c f)=jointRows μ word coarse w c :=
    sum_measured_fibers μ fine hf _ ((hw (measurableSet_singleton w)).inter (hc (measurableSet_singleton c)))
  have hFC (c : C) (f : F) : (∑ w,p w c f)=jointRows μ fine coarse f c := by
    unfold p jointRows
    simpa only [Set.inter_assoc,Set.inter_left_comm,Set.inter_comm] using
      sum_measured_fibers μ word hw _ ((hf (measurableSet_singleton f)).inter (hc (measurableSet_singleton c)))
  have E := entropy_block_chain p (fun _ _ _=>ENNReal.toReal_nonneg)
  simpa only [hWC,hWF,hFC,joint_rows_snd μ word coarse hw hc,
    joint_rows_snd μ word fine hw hf,conditionalEntropy,entropy] using E

theorem bounded_conditional_entropy {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X→I) (g : X→J)
    (hf : Measurable f) (hg : Measurable g)
    (allowed : I→Finset J) {B : ℝ} (hB : 0<B) (hCard : ∀ i,((allowed i).card:ℝ)≤B)
    (hAllowed : ∀ᵐ x ∂μ, g x∈allowed (f x)) :
    conditionalEntropy μ f g≤log B := by
  have hZero (i : I) (j : J) (h : j∉allowed i) : jointRows μ f g i j=0 := by
    have h₀ : μ (f⁻¹' {i}∩g⁻¹' {j})=0 := by
      apply measure_mono_null _ (ae_iff.mp hAllowed)
      intro x hx
      have h1 : f x=i := hx.1
      have h2 : g x=j := hx.2
      simpa only [Set.mem_setOf_eq,h1,h2] using h
    unfold jointRows Measure.real
    rw [h₀,ENNReal.toReal_zero]
  have hRow (i : I) : rowConditional (jointRows μ f g i)≤labelProbability μ f i*log B := by
    have H := (row_entropy_bounds (jointRows μ f g i) (fun _=>ENNReal.toReal_nonneg)
      (allowed i) (hZero i) hB (hCard i)).2
    unfold rowConditional
    rw [joint_rows_fst μ f g hf hg] at H ⊢
    linarith only [H]
  calc
    _ ≤ ∑ i,labelProbability μ f i*log B := sum_le_sum (fun i _=>hRow i)
    _ = _ := by rw [← sum_mul,label_total μ f hf,one_mul]

/-- The two bounded geometrical ambiguities for the coarse label
cost their logs. The fine information given the actual prefix is
otherwise preserved by the entropy chain. -/
theorem observation_block_gain
    (μ : Measure X) [IsProbabilityMeasure μ] (word : X→W) (coarse : X→C) (fine : X→F)
    (hw : Measurable word) (hc : Measurable coarse) (hf : Measurable fine)
    (Wc : W→Finset C) (Fc : F→Finset C) {B K : ℝ} (hB : 0<B) (hK : 0<K)
    (hWc : ∀ w,((Wc w).card:ℝ)≤B) (hFc : ∀ f,((Fc f).card:ℝ)≤K)
    (hW : ∀ᵐ x ∂μ,coarse x∈Wc (word x)) (hF : ∀ᵐ x ∂μ,coarse x∈Fc (fine x)) :
    entropy μ coarse+conditionalEntropy μ word fine-log B-log K≤entropy μ fine := by
  have H := observation_chain μ word coarse fine hw hc hf
  have h1 := bounded_conditional_entropy μ word coarse hw hc Wc hB hWc hW
  have h2 := bounded_conditional_entropy μ fine coarse hf hc Fc hK hFc hF
  linarith only [H,h1,h2]

theorem conditional_entropy_rows
    {I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsFiniteMeasure μ] (word : X→I) (g : X→J)
    (hw : Measurable word) (hg : Measurable g) :
    conditionalEntropy μ word g=
      ∑ i,labelProbability μ word i * entropy (ProbabilityTheory.cond μ (word⁻¹' {i})) g := by
  unfold conditionalEntropy
  apply Finset.sum_congr rfl
  intro i _
  rw [rowConditional_formula (jointRows μ word g i) (fun _=>ENNReal.toReal_nonneg),joint_rows_fst μ word g hw hg]
  congr 1
  unfold entropy
  apply Finset.sum_congr rfl
  intro j _
  unfold jointRows labelProbability Measure.real
  rw [ProbabilityTheory.cond_apply' (hg (measurableSet_singleton j)),ENNReal.toReal_mul,
    ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]

theorem entropy_map_observation {Y I : Type*} [MeasurableSpace Y]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) (G : X→Y) (g : Y→I) (hG : Measurable G) (hg : Measurable g) :
    entropy (Measure.map G μ) g=entropy μ (g∘G) := by
  unfold entropy
  apply Finset.sum_congr rfl
  intro i _
  unfold labelProbability Measure.real
  rw [Measure.map_apply hG (hg (measurableSet_singleton i))]
  rfl

/-- The fine reading given the actual prefix dominates the entropy
of a boundedly ambiguous tail reading (on the genuine conditional
measures, not normalized formal weights without a source law). -/
theorem conditional_entropy_tail
    {Y I : Type*} [MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (word : X→W) (fine : X→F) (hw : Measurable word) (hf : Measurable fine)
    (tail : W→X→Y) (g : W→Y→I) (hTailM : ∀ w,Measurable (tail w)) (hg : ∀ w,Measurable (g w))
    (hTail : ∀ w,μ (word⁻¹' {w})≠0 →
      Measure.map (tail w) (ProbabilityTheory.cond μ (word⁻¹' {w}))=ν)
    (A : W→F→Finset I) {B : ℝ} (hB : 0<B) (hCard : ∀ w f,((A w f).card:ℝ)≤B)
    (hA : ∀ w x,word x=w → g w (tail w x)∈A w (fine x)) :
    (∑ w,labelProbability μ word w*entropy ν (g w))-log B≤conditionalEntropy μ word fine := by
  let P (w : W) := labelProbability μ word w
  let Q (w : W) := ProbabilityTheory.cond μ (word⁻¹' {w})
  have hPer (w : W) : P w*entropy ν (g w)-P w*log B≤P w*entropy (Q w) fine := by
    by_cases hZ : μ (word⁻¹' {w})=0
    · simp only [P,labelProbability,Measure.real_def,hZ,ENNReal.toReal_zero,zero_mul,sub_zero,le_rfl]
    · letI : IsProbabilityMeasure (Q w) := ProbabilityTheory.cond_isProbabilityMeasure hZ
      have hA' : ∀ᵐ x ∂Q w,(g w∘tail w) x∈A w (fine x) :=
        ProbabilityTheory.ae_cond_of_forall_mem (hw (measurableSet_singleton w))
          (fun x hx=>hA w x hx)
      have H := actual_observation_entropy (Q w) fine (g w∘tail w) hf ((hg w).comp (hTailM w))
        (A w) hB (hCard w) hA'
      change entropy (Q w) (g w∘tail w)≤entropy (Q w) fine+log B at H
      rw [← entropy_map_observation _ (tail w) (g w) (hTailM w) (hg w),hTail w hZ] at H
      have H' := mul_le_mul_of_nonneg_left H (show 0≤P w from ENNReal.toReal_nonneg)
      rw [mul_add] at H'
      linarith only [H']
  have E := Finset.sum_le_sum fun w (_ : w∈Finset.univ)=>hPer w
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,
    show ∑ w,P w=1 from label_total μ word hw,one_mul] at E
  rw [conditional_entropy_rows μ word fine hw hf]
  exact E

theorem actual_prefix_block_bound
    {Y I : Type*} [MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (word : X→W) (coarse : X→C) (fine : X→F)
    (hw : Measurable word) (hc : Measurable coarse) (hf : Measurable fine)
    (tail : W→X→Y) (g : W→Y→I) (hTailM : ∀ w,Measurable (tail w)) (hg : ∀ w,Measurable (g w))
    (hTail : ∀ w,μ (word⁻¹' {w})≠0 →
      Measure.map (tail w) (ProbabilityTheory.cond μ (word⁻¹' {w}))=ν)
    (A : W→F→Finset I) {B₀ : ℝ} (hB₀ : 0<B₀) (hCard : ∀ w f,((A w f).card:ℝ)≤B₀)
    (hA : ∀ w x,word x=w → g w (tail w x)∈A w (fine x))
    (Wc : W→Finset C) (Fc : F→Finset C) {B K : ℝ} (hB : 0<B) (hK : 0<K)
    (hWc : ∀ w,((Wc w).card:ℝ)≤B) (hFc : ∀ f,((Fc f).card:ℝ)≤K)
    (hW : ∀ᵐ x ∂μ,coarse x∈Wc (word x)) (hF : ∀ᵐ x ∂μ,coarse x∈Fc (fine x)) :
    entropy μ coarse+(∑ w,labelProbability μ word w*entropy ν (g w))-
      log B₀-log B-log K≤entropy μ fine := by
  have h₁ := conditional_entropy_tail μ ν word fine hw hf tail g hTailM hg hTail A hB₀ hCard hA
  have h₂ := observation_block_gain μ word coarse fine hw hc hf Wc Fc hB hK hWc hFc hW hF
  linarith only [h₁,h₂]

#print axioms observation_chain
#print axioms bounded_conditional_entropy
#print axioms observation_block_gain
#print axioms conditional_entropy_rows
#print axioms entropy_map_observation
#print axioms conditional_entropy_tail
#print axioms actual_prefix_block_bound
end ConditionalPowers.EntropyObservations
