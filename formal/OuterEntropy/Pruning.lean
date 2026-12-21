import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import OuterEntropy.Variation

/-! Simultaneous lower bounds on the conditional probability of a
single high-mass restriction under incomparable observations. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OuterEntropy.Pruning

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → MeasurableSpace Ω} {t : ι → ℝ} {A : Set Ω}

lemma observed_lower {d : MeasurableSpace Ω} {G B : Set Ω} {a : ℝ}
    (sub : d ≤ m) (hG : MeasurableSet[m] G) (hB : MeasurableSet[d] B)
    (tests : ∀ E, MeasurableSet[d] E → a * μ.real (E \ B) ≤ μ.real (G ∩ E)) :
    ∀ᵐ ω ∂μ, ω ∉ B → a ≤ μ[G.indicator (fun _ => (1 : ℝ)) | d] ω := by
  let f := Bᶜ.indicator (fun _ => a)
  let g := G.indicator (fun _ => (1 : ℝ))
  have hf : StronglyMeasurable[d] f := stronglyMeasurable_const.indicator hB.compl
  have hi : Integrable f μ := (integrable_const a).indicator (sub _ hB.compl)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hG
  have hc : StronglyMeasurable[d] (μ[g | d]) := stronglyMeasurable_condExp
  have ht : f ≤ᵐ[μ.trim sub] μ[g | d] := by
    apply ae_le_of_forall_setIntegral_le (hi.trim sub hf) (integrable_condExp.trim sub hc)
    intro E hE _
    rw [← setIntegral_trim sub hf hE, ← setIntegral_trim sub hc hE, setIntegral_condExp sub hg hE]
    unfold f g
    rw [setIntegral_indicator (sub _ hB.compl), setIntegral_indicator hG,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      inter_comm E G]
    exact tests E hE
  filter_upwards [ae_le_of_ae_le_trim ht] with ω hω
  intro h
  change f ω ≤ μ[g | d] ω at hω
  rw [show f ω = a from indicator_of_mem h _] at hω
  exact hω

/-- On the retained set, all the observations simultaneously assign
that same set at least their prescribed conditional probabilities. -/
theorem simultaneous [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : MeasurableSet A) (sub : ∀ i, D i ≤ m)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ A ∧ μ.real A - ∑' i, t i ≤ μ.real G ∧
      ∀ᵐ ω ∂μ, ω ∈ G → ∀ i, t i ≤ μ[G.indicator (fun _ => (1 : ℝ)) | D i] ω := by
  obtain ⟨B, hcost, hmax⟩ := exists_maximal (μ := μ) hA sub ht hs
  have hG := keep_measurable hA sub B
  refine ⟨keep A B, hG, diff_subset, hcost, ?_⟩
  have all := ae_all_iff.mpr fun i =>
    observed_lower (sub i) hG (B.property i) (variation sub ht hs B hmax i)
  filter_upwards [all] with ω hω h i
  exact hω i (fun he => h.2 (mem_iUnion.mpr ⟨i,he⟩))

end OuterEntropy.Pruning
