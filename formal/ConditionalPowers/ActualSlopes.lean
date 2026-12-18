import ConditionalPowers.CylinderDisintegration
import ConditionalPowers.SubmeasureSlope
import ConditionalPowers.UpperConditional

/-! Assemble the lower and upper conditional local slopes for the actual
coding-space regular conditional law, under the finite-scale cylinder
and density inputs of the manuscript. -/
noncomputable section
namespace ConditionalPowers.ActualSlopes

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
open ConditionalPowers.FibreMeasure ConditionalPowers.SubmeasureSlope

variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

/-- Full conditional lower slope from the actual restricted-address
ball estimates. Since the coding map is generally non-injective, the
pieces are submeasures of the full image law, not presumed to be
restrictions of that image law. -/
theorem ae_lower_from_good_address_inequality (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Y) (hF : Measurable F) (G : Ω → X) (hG : Measurable G)
    {t s C : ℝ} (hC : 0 < C) (hs : 0 ≤ s) (hExact : exactLocal (μ.map G) t)
    (hData : ∀ᵐ y ∂μ.map F,
      ∃ (S : ℕ → Set Ω) (D : ℝ), 0 < D ∧
      (∀ᵐ x ∂condDistrib id F μ y, x ∈ ⋃ m,S m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id F μ y).restrict (S m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
          D*Real.exp (s*n)*(μ.map G).real (ball z (C*Real.exp (-(n:ℝ))))) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂(condDistrib id F μ y).map G, ∀ b<t-s,
      ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope ((condDistrib id F μ y).map G) z r := by
  have hComp : ((condDistrib id F μ).map G) ∘ₘ μ.map F = μ.map G := by
    rw [←Measure.map_comp _ _ hG,condDistrib_comp_map hF.aemeasurable measurable_id.aemeasurable]
    simp
  have hSource' : ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂(condDistrib id F μ y).map G,
      z ∈ (μ.map G).support ∧ Tendsto (localSlope (μ.map G) z) (𝓝[>] 0) (𝓝 t) := by
    have hSu : ∀ᵐ z ∂μ.map G, z ∈ (μ.map G).support := Measure.support_mem_ae
    have H : ∀ᵐ z ∂((condDistrib id F μ).map G) ∘ₘ μ.map F,
        z ∈ (μ.map G).support ∧ Tendsto (localSlope (μ.map G) z) (𝓝[>] 0) (𝓝 t) := by
      rw [hComp]
      exact hSu.and hExact
    simpa only [Kernel.map_apply _ hG] using Measure.ae_ae_of_ae_comp H
  filter_upwards [hData,hSource'] with y ⟨S,D,hD,hCover,hB⟩ hSource
  let ν := (condDistrib id F μ y).map G
  apply ae_map_of_restriction_exhaustion (condDistrib id F μ y) G hG S hCover
    (fun z => ∀ b<t-s, ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope ν z r)
  intro m
  let η := ((condDistrib id F μ y).restrict (S m)).map G
  have hPart : η ≤ ν := Measure.map_mono Measure.restrict_le_self hG
  have hSrc := (Measure.absolutelyContinuous_of_le hPart) hSource
  exact ae_lower_from_comparison_and_discrete_bound (μ.map G) ν η hPart hC hD hs hSrc
    (ConditionalPowers.ConditionalMixtures.part_comparison η ν hPart)
    (Filter.Eventually.of_forall fun z => hB m z)


omit [HasBesicovitchCovering X] in
/-- Lipschitz observations on the source image carry the actual image of
the address conditional law on their fibres; the same kernel really
disintegrates the source image. Thus the upper-slope theorem applies to
the actual kernel rather than an unspecified family of measures. -/
theorem ae_upper_actual {k : ℕ} {L : ℝ≥0} (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Ω → X) (hG : Measurable G) (f : X → Fin k → ℝ) (hf : LipschitzWith L f)
    {t : ℝ} (hExact : exactLocal (μ.map G) t) (ht : (k:ℝ) ≤ t)
    (hAC : μ.map (f ∘ G) ≪ volume) :
    ∀ᵐ y ∂μ.map (f ∘ G), ∀ᵐ z ∂(condDistrib id (f ∘ G) μ y).map G, ∀ b>t-k,
      ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ((condDistrib id (f ∘ G) μ y).map G) z r < b := by
  let F := f ∘ G
  let K := (condDistrib id F μ).map G
  have hF : Measurable F := hf.continuous.measurable.comp hG
  have hComp : K ∘ₘ μ.map F = μ.map G := by
    rw [show K = (condDistrib id F μ).map G from rfl, ←Measure.map_comp _ _ hG,
      condDistrib_comp_map hF.aemeasurable measurable_id.aemeasurable]
    simp
  have hFibre : ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂K y, f z = y := by
    filter_upwards [ConditionalPowers.ConditionalKernel.ae_condDistrib_fibre μ hF] with y hy
    rw [show K y = (condDistrib id F μ y).map G from Kernel.map_apply _ hG y]
    exact (ae_map_iff hG.aemeasurable (measurableSet_eq_fun hf.continuous.measurable measurable_const)).2 hy
  have hMeas (A : Set X) (hm : MeasurableSet A) : Measurable fun y => K y A :=
    Kernel.measurable_coe K hm
  have hDis (A : Set X) (hm : MeasurableSet A) : (∫⁻ y, K y A ∂μ.map F) = (μ.map G) A := by
    rw [←Measure.bind_apply hm K.aemeasurable]
    exact congrArg (fun M : Measure X => M A) hComp
  simpa only [show ∀ y, K y = (condDistrib id F μ y).map G from Kernel.map_apply _ hG]
    using ConditionalPowers.UpperConditional.upper_conditional_of_exact_source
      (μ.map G) f hf hExact ht (μ.map F) hAC K hFibre hMeas hDis

/-- Matching lower estimates with arbitrarily small losses and the
actual upper estimate give the asserted local dimension for the actual
conditional law. -/
theorem ae_exact_actual {k : ℕ} {L : ℝ≥0} (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Ω → X) (hG : Measurable G) (f : X → Fin k → ℝ) (hf : LipschitzWith L f)
    {t : ℝ} (hExact : exactLocal (μ.map G) t) (ht : (k:ℝ) ≤ t)
    (hAC : μ.map (f ∘ G) ≪ volume)
    (hData : ∀ j : ℕ, ∀ᵐ y ∂μ.map (f ∘ G),
      ∃ (S : ℕ → Set Ω) (D C : ℝ), 0 < D ∧ 0 < C ∧
      (∀ᵐ x ∂condDistrib id (f ∘ G) μ y, x ∈ ⋃ m,S m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id (f ∘ G) μ y).restrict (S m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
          D*Real.exp (((k:ℝ)+1/((j:ℝ)+1))*n)*
            (μ.map G).real (ball z (C*Real.exp (-(n:ℝ))))) :
    ∀ᵐ y ∂μ.map (f ∘ G), exactLocal ((condDistrib id (f ∘ G) μ y).map G) (t-k) := by
  let F := f ∘ G
  have hF : Measurable F := hf.continuous.measurable.comp hG
  let ν (y : Fin k → ℝ) := (condDistrib id F μ y).map G
  let ρ := μ.map G
  have hComp : ((condDistrib id F μ).map G) ∘ₘ μ.map F = μ.map G := by
    rw [←Measure.map_comp _ _ hG,condDistrib_comp_map hF.aemeasurable measurable_id.aemeasurable]
    simp
  have hSource : ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂ν y,
      z ∈ ρ.support ∧ Tendsto (localSlope ρ z) (𝓝[>] 0) (𝓝 t) := by
    have hSu : ∀ᵐ z ∂μ.map G, z ∈ (μ.map G).support := Measure.support_mem_ae
    have H : ∀ᵐ z ∂((condDistrib id F μ).map G) ∘ₘ μ.map F,
        z ∈ (μ.map G).support ∧ Tendsto (localSlope (μ.map G) z) (𝓝[>] 0) (𝓝 t) := by
      rw [hComp]
      exact hSu.and hExact
    simpa only [Kernel.map_apply _ hG] using Measure.ae_ae_of_ae_comp H
  have hLower : ∀ᵐ y ∂μ.map F, ∀ j : ℕ, ∀ᵐ z ∂ν y, ∀ b<t-((k:ℝ)+1/((j:ℝ)+1)),
      ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope (ν y) z r := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hData j,hSource] with y ⟨S,D,C,hD,hC,hCover,hB⟩ hSource
    let K := condDistrib id F μ y
    apply ae_map_of_restriction_exhaustion K G hG S hCover
      (fun z => ∀ b<t-((k:ℝ)+1/((j:ℝ)+1)), ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope (ν y) z r)
    intro m
    let η := ((condDistrib id F μ y).restrict (S m)).map G
    have hPart : η ≤ ν y := Measure.map_mono Measure.restrict_le_self hG
    exact ae_lower_from_comparison_and_discrete_bound ρ (ν y) η hPart hC hD (by positivity)
      ((Measure.absolutelyContinuous_of_le hPart) hSource)
      (ConditionalPowers.ConditionalMixtures.part_comparison η (ν y) hPart)
      (Filter.Eventually.of_forall fun z => hB m z)
  filter_upwards [hLower,ae_upper_actual μ G hG f hf hExact ht hAC] with y hy hup
  have hAll : ∀ᵐ z ∂ν y, ∀ j : ℕ, ∀ b<t-((k:ℝ)+1/((j:ℝ)+1)),
      ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope (ν y) z r := ae_all_iff.mpr hy
  change exactLocal (ν y) (t-k)
  filter_upwards [hAll,hup] with z hz hu
  apply tendsto_order.2
  refine ⟨?_,hu⟩
  intro b hb
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0<t-k-b by linarith)
  exact hz j b (by linarith)
end ConditionalPowers.ActualSlopes
