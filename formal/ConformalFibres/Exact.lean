import ConformalFibres.ACDimension

/-! Exact logarithmic conditional dimension from the source and reference
exponents, the regular geometric cuts and the uniform density estimate. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {P : Measure Ω} {π : Ω → X} {F : X → Y} {m : Measure Y} {p q : ℝ}

omit [MetricSpace Y] [BorelSpace Y] [BorelSpace X] in
theorem StopLevel.output_ac {r R B : ℝ≥0∞} (d : StopLevel P π F m p r R B)
    (hπ : Measurable π) (hF : Measurable F) : (P.map π).map F ≪ m := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [Measure.map_apply hF hA, Measure.map_apply hπ (hF hA)]
  have hsub : π ⁻¹' (F ⁻¹' A) ⊆ ⋃ i, (F ∘ π) ⁻¹' A ∩ d.cell i := by
    intro ω hω
    obtain ⟨i, hi⟩ := d.cover ω
    exact mem_iUnion.mpr ⟨i, hω, hi⟩
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro i
  rw [← Measure.restrict_apply ((hF.comp hπ) hA), ← Measure.map_apply (hF.comp hπ) hA,
    d.normalized, Measure.smul_apply,
    withDensity_absolutelyContinuous m (d.density i) hzero, smul_zero]

variable [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X]
    [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    [IsFiniteMeasure P] [IsLocallyFiniteMeasure m]
    {C C' r : ℝ≥0∞} {u R v : ℕ → ℝ≥0∞} {s D : ℝ}

/-- The base radius is r^j. The enlarged source and target radii need
only agree on the logarithmic scale. D is the output dimension. -/
theorem conditional_exact_dimension
    (cuts : ∀ j : ℕ, StopLevel P π F m p (r ^ j) (R j) (C * (r ^ (-D * (1 / q))) ^ j))
    (grid : ∀ j : ℕ, BallCover (P.map π) F (u j) (r ^ j) (v j) C')
    (hπ : Measurable π) (hF : Measurable F)
    (hpq : p.HolderConjugate q) (hr : 0 < r) (hr' : r < 1)
    (hC : C ≠ ∞) (hC' : C' ≠ ∞)
    (hu : LogScales r u) (hR : LogScales r R) (hv : LogScales r v)
    (hsrc : ExactDimension (P.map π) s) (hm : ExactDimension m D) (hDs : D < s) :
    ∀ᵐ y ∂(P.map π).map F,
        ExactDimension (condDistrib id F (P.map π) y) (s - D) := by
  have hac := (cuts 0).output_ac hπ hF
  have hlo := hsrc.scales hr hr' hu
  have hhi := hsrc.scales hr hr' hR
  have ho := (hm.of_ac hac).scales hr hr' hv
  obtain ⟨a, b, ha, hb, hap⟩ := approximating_exponents (sub_pos.mpr hDs)
  have hlow (n : ℕ) : ∀ᵐ y ∂(P.map π).map F,
      LocalPower (condDistrib id F (P.map π) y) (a n) := by
    apply conditional_dimension_lower cuts hπ hF
      (((P.map π).map F).measurable_rnDeriv m)
      ((((P.map π).map F).withDensity_rnDeriv_eq m hac).symm)
      hpq hr hr' hC (ha n)
    exact fun t ht => hhi.mono (fun _ hx => hx.2 t ht)
  have hupp (n : ℕ) : ∀ᵐ y ∂(P.map π).map F,
      LocalMass (condDistrib id F (P.map π) y) (b n) := by
    apply conditional_dimension_upper grid hF hC' hr hr' hDs.le (hb n)
    · exact fun t ht => hlo.mono (fun _ hx => hx.1 t ht)
    · exact fun t ht => ho.mono (fun _ hx => hx.2 t ht)
  filter_upwards [ae_all_iff.mpr hlow, ae_all_iff.mpr hupp]
    with y hy hy' using exact_of_approximants hy hy' hap

end ConformalFibres
