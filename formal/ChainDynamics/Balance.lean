import ChainDynamics.Atoms

/-! One uncrossing step as a balanced transfer of finite mass. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The half-sum of two image measures of a finite source. -/
def halfImages (ρ : Measure (X × X)) (f g : X × X → X) : Measure X :=
  (1 / 2 : ℝ≥0∞) • (ρ.map f + ρ.map g)

theorem halfImages_mass {ρ : Measure (X × X)} {f g : X × X → X} (hf : Measurable f)
    (hg : Measurable g) : halfImages ρ f g Set.univ = ρ Set.univ := by
  unfold halfImages
  rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply hf MeasurableSet.univ,
    Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
    smul_eq_mul, mul_add, mul_comm (1 / 2 : ℝ≥0∞), one_div]
  exact ENNReal.add_halves _

theorem halfImages_finite {ρ : Measure (X × X)} [IsFiniteMeasure ρ]
    {f g : X × X → X} (hf : Measurable f) (hg : Measurable g) :
    IsFiniteMeasure (halfImages ρ f g) :=
  ⟨by rw [halfImages_mass hf hg]; exact measure_lt_top _ _⟩

def bit (s : Set X) : X → ℝ := s.indicator (fun _ => 1)

theorem bit_integrable {s : Set X} (hs : MeasurableSet s)
    {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    {f : Y → X} (hf : Measurable f) : Integrable (fun z => bit s (f z)) ρ := by
  have he : (fun z => bit s (f z)) = (f ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : f z ∈ s <;> simp [bit, hz]
  rw [he]
  exact (integrable_const _).indicator (hs.preimage hf)

theorem bit_mass {s : Set X} (hs : MeasurableSet s) (m : Measure X) :
    (∫ x, bit s x ∂m) = m.real s := by
  unfold bit
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

theorem halfImages_integral {s : Set X} (hs : MeasurableSet s) (ρ : Measure (X × X))
    [IsFiniteMeasure ρ] {f g : X × X → X} (hf : Measurable f) (hg : Measurable g) :
    (∫ z, bit s (f z) + bit s (g z) ∂ρ) = 2 * (halfImages ρ f g).real s := by
  have ha : Integrable (bit s) (ρ.map f) := (integrable_const _).indicator hs
  have hb : Integrable (bit s) (ρ.map g) := (integrable_const _).indicator hs
  rw [← bit_mass hs (halfImages ρ f g), integral_add (bit_integrable hs ρ hf)
    (bit_integrable hs ρ hg)]
  unfold halfImages
  rw [integral_smul_measure, integral_add_measure ha hb, integral_map hf.aemeasurable
    ha.aestronglyMeasurable, integral_map hg.aemeasurable hb.aestronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

namespace Operations

variable [Lattice X] (op : Operations X) (μ : ProbabilityMeasure X)

def crossingPairs (μ : ProbabilityMeasure X) : Measure (X × X) :=
  ((μ : Measure X).prod (μ : Measure X)).restrict (crossings X)

instance : IsFiniteMeasure (crossingPairs μ) := by
  unfold crossingPairs
  infer_instance

def incoming (μ : ProbabilityMeasure X) : Measure X :=
  halfImages (crossingPairs μ) (fun z => z.1 ⊓ z.2) (fun z => z.1 ⊔ z.2)

def outgoing (μ : ProbabilityMeasure X) : Measure X :=
  halfImages (crossingPairs μ) Prod.fst Prod.snd

include op in
theorem incoming_finite : IsFiniteMeasure (incoming μ) :=
  halfImages_finite op.meet op.join

instance : IsFiniteMeasure (outgoing μ) := halfImages_finite measurable_fst measurable_snd

include op in
theorem incoming_mass : incoming μ Set.univ =
    ((μ : Measure X).prod (μ : Measure X)) (crossings X) := by
  unfold incoming
  rw [halfImages_mass op.meet op.join, crossingPairs, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]

theorem outgoing_mass : outgoing μ Set.univ =
    ((μ : Measure X).prod (μ : Measure X)) (crossings X) := by
  unfold outgoing
  rw [halfImages_mass measurable_fst measurable_snd, crossingPairs,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

theorem balance :
    (op.uncross μ : Measure X) + outgoing μ = (μ : Measure X) + incoming μ := by
  haveI := op.incoming_finite μ
  ext s hs
  let ρ := crossingPairs μ
  have ih : Test (bit s) := fun _ _ => (integrable_const _).indicator hs
  have hi := (op.change_formula μ ih).2
  rw [bit_mass hs, bit_mass hs] at hi
  have hr : (∫ z, change (bit s) z ∂ρ) =
      ∫ z, change (bit s) z ∂(μ : Measure X).prod (μ : Measure X) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : z.1 ≤ z.2 ∨ z.2 ≤ z.1 := not_not.mp hz
    rcases h with h | h
    · simp [change, inf_eq_left.mpr h, sup_eq_right.mpr h]
    · simp [change, inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  have h₁ : Integrable (fun z : X × X => bit s (z.1 ⊓ z.2) + bit s (z.1 ⊔ z.2)) ρ :=
    (bit_integrable hs ρ op.meet).add (bit_integrable hs ρ op.join)
  have h₂ : Integrable (fun z : X × X => bit s z.1 + bit s z.2) ρ :=
    (bit_integrable hs ρ measurable_fst).add (bit_integrable hs ρ measurable_snd)
  unfold change at hr
  rw [integral_sub h₁ h₂, halfImages_integral hs ρ op.meet op.join,
    halfImages_integral hs ρ measurable_fst measurable_snd] at hr
  have he : (incoming μ).real s * 2 - (outgoing μ).real s * 2 =
      2 * (((op.uncross μ : Measure X).real s) - (μ : Measure X).real s) := by
    rw [mul_comm, mul_comm _ 2]
    exact hr.trans hi
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((op.uncross μ : Measure X) + outgoing μ).real s =
    ((μ : Measure X) + incoming μ).real s
  rw [measureReal_add_apply, measureReal_add_apply]
  linarith

end Operations

end AnalyticSpectrum.Uncross
