import ChainDynamics.Balance

/-! The mass of incomparable pairs inside a measurable subset, computed
by integrating the local incomparable-neighbor mass. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X]

def neighbors (s : Set X) (x : X) : Set X := {y | y ∈ s ∧ (x, y) ∈ crossings X}

def degree (μ : ProbabilityMeasure X) (s : Set X) (x : X) : ℝ :=
  (μ : Measure X).real (neighbors s x)

def crossingMass (μ : ProbabilityMeasure X) (s : Set X) : ℝ :=
  ∫ x in s, degree μ s x ∂(μ : Measure X)

theorem neighbors_measurable (hm : MeasurableSet (crossings X)) {s : Set X}
    (hs : MeasurableSet s) (x : X) : MeasurableSet (neighbors s x) :=
  hs.inter (hm.preimage (measurable_const.prodMk measurable_id))

variable (μ : ProbabilityMeasure X) {s : Set X}

theorem degree_measurable (hm : MeasurableSet (crossings X)) (hs : MeasurableSet s) :
    Measurable (degree μ s) := by
  have h : MeasurableSet ((Prod.snd ⁻¹' s) ∩ crossings X) :=
    (measurable_snd hs).inter hm
  exact (measurable_measure_prodMk_left (ν := (μ : Measure X)) h).ennreal_toReal

theorem degree_nonneg : 0 ≤ degree μ s := fun _ => ENNReal.toReal_nonneg

theorem degree_mono {t : Set X} (ht : t ⊆ s) : degree μ t ≤ degree μ s :=
  fun _ => measureReal_mono (fun _ hy => ⟨ht hy.1, hy.2⟩)

theorem degree_integrable (hm : MeasurableSet (crossings X)) (hs : MeasurableSet s) :
    Integrable (degree μ s) (μ : Measure X) := by
  refine (integrable_const (1 : ℝ)).mono' (degree_measurable μ hm hs).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (degree_nonneg μ x)]
  have hu := measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ (neighbors s x))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using hu

theorem crossingMass_nonneg : 0 ≤ crossingMass μ s :=
  integral_nonneg (degree_nonneg μ)

theorem crossingMass_univ (hm : MeasurableSet (crossings X)) :
    crossingMass μ Set.univ =
      ((μ : Measure X).prod (μ : Measure X)).real (crossings X) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  have hi : Integrable (bit (crossings X)) ρ := (integrable_const _).indicator hm
  rw [← bit_mass hm, integral_prod _ hi]
  unfold crossingMass
  rw [Measure.restrict_univ]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : (fun y => bit (crossings X) (x, y)) = bit (neighbors Set.univ x) := by
    funext y
    by_cases h : (x, y) ∈ crossings X <;> simp [bit, neighbors, h]
  change degree μ Set.univ x = ∫ y, bit (crossings X) (x, y) ∂(μ : Measure X)
  rw [he, bit_mass (neighbors_measurable hm MeasurableSet.univ x)]
  rfl

theorem crossingMass_mono (hm : MeasurableSet (crossings X)) (hs : MeasurableSet s)
    {t : Set X} (ht : MeasurableSet t) (hsub : t ⊆ s) :
    crossingMass μ t ≤ crossingMass μ s := by
  have hi := degree_integrable μ hm hs
  calc
    _ ≤ ∫ x in t, degree μ s x ∂(μ : Measure X) :=
      integral_mono (degree_integrable μ hm ht).integrableOn hi.integrableOn (degree_mono μ hsub)
    _ ≤ _ := setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall (degree_nonneg μ)) (Eventually.of_forall hsub)

theorem crossingMass_remove (hm : MeasurableSet (crossings X)) (hs : MeasurableSet s)
    {a : ℝ} (ha : ∀ y ∈ s, a ≤ degree μ s y) (x : X) :
    crossingMass μ (s \ neighbors s x) + degree μ s x * a ≤ crossingMass μ s := by
  let B := neighbors s x
  have hB : MeasurableSet B := neighbors_measurable hm hs x
  have hsub : B ⊆ s := fun _ h => h.1
  have hi := degree_integrable μ hm hs
  have hl : (μ : Measure X).real B * a ≤ ∫ y in B, degree μ s y ∂(μ : Measure X) := by
    have hh := integral_mono_ae (integrable_const a) (hi.integrableOn (s := B))
      ((ae_restrict_mem hB).mono fun y hy => ha y (hsub hy))
    rwa [setIntegral_const, smul_eq_mul] at hh
  have hu : crossingMass μ (s \ B) ≤ ∫ y in s \ B, degree μ s y ∂(μ : Measure X) :=
    integral_mono (degree_integrable μ hm (hs.diff hB)).integrableOn hi.integrableOn
      (degree_mono μ Set.diff_subset)
  rw [setIntegral_diff hB hi.integrableOn hsub] at hu
  change crossingMass μ (s \ B) + (μ : Measure X).real B * a ≤ ∫ y in s, degree μ s y ∂(μ : Measure X)
  linarith

end AnalyticSpectrum.Uncross
