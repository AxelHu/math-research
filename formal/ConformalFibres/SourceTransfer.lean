import ConformalFibres.CutBounds
import ConformalFibres.Reweight

/-! Apply the posterior estimates for the test laws. Only source
dimensions are supplied, and the test observations are localized
independently on each old chart. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → X} {F : X → Y}
    {m : Measure Y} [IsLocallyFiniteMeasure m] {D s : ℝ}

theorem CutBounds.lower_dimH (d : CutBounds P π F m D) (hex : ExactDimension (P.map π) s)
    {t : ℝ≥0} (ht : (t : ℝ) < s - D) :
    ∀ᵐ y ∂m, y ∈ range F → (t : ℝ≥0∞) ≤ dimH (F ⁻¹' {y}) := by
  have hF := d.continuousObservation.measurable
  have hac := (d.cuts 0).output_ac d.measurableCode hF
  have hloc : ∀ᵐ y ∂(P.map π).map F,
      LocalPower (condDistrib id F (P.map π) y) t := by
    apply conditional_dimension_lower d.cuts d.measurableCode hF
      (((P.map π).map F).measurable_rnDeriv m)
      ((((P.map π).map F).withDensity_rnDeriv_eq m hac).symm)
      d.conjugate d.pos d.small d.Cfin ht
    exact fun b hb => (hex.scales d.pos d.small d.scales).mono (fun _ hx => hx.2 b hb)
  have hback := image_restrict_ac d.descendants
  apply ae_imp_of_ae_restrict
  filter_upwards [hloc.filter_mono hback.ae_le,
    (ae_disintegrate_graph hF).filter_mono hback.ae_le] with y hy hs
  exact hy.le_support_dimH.trans
    (dimH_mono (Measure.support_subset_of_isClosed
      (isClosed_singleton.preimage d.continuousObservation) hs))

variable [TopologicalSpace Ω] [BorelSpace Ω] [P.IsOpenPosMeasure] [NoAtoms m]
    {R : Set X} {Ω' : Type*} [MeasurableSpace Ω']

/-- Local Hausdorff lower bound by replacing the weights. The test
measures may use a different coding. They need no posterior hypothesis. -/
theorem support_lower_by_source_dimensions (d : ChartBounds P π F R m)
    (T : ℕ → X → X) (hT : ∀ i, range (T i) = π '' d.cylinder i)
    (hanti : ∀ i, ∃ K, AntilipschitzWith K (T i))
    (Q : ℕ → Measure Ω') [∀ n, IsFiniteMeasure (Q n)] (π' : ℕ → Ω' → X)
    (s' : ℕ → ℝ) (t : ℕ → ℝ≥0)
    (hsrc : ∀ n, ExactDimension ((Q n).map (π' n)) (s' n))
    (hcut : ∀ i n, CutBounds (Q n) (π' n) (F ∘ T i) m D)
    (ht : ∀ n, (t n : ℝ) < s' n - D) :
    ∀ᵐ y ∂(P.map π).map F, ∀ U : Set X, IsOpen U →
      (U ∩ (condDistrib id F (P.map π) y).support).Nonempty →
      (⨆ n, (t n : ℝ≥0∞)) ≤ dimH (U ∩ (condDistrib id F (P.map π) y).support) := by
  exact reweight_open_support d T hT hanti t
    (fun i n => (hcut i n).lower_dimH (hsrc n) (ht n))

end ConformalFibres
