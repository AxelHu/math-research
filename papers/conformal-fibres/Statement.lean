import ConformalFibres

/-! Preprint 300. The first example only needs the coding, the scaled
density hypotheses and the topology. The second takes the two finite
cover estimates and the exact dimension of the input laws. The third
uses reweighted source laws to reach every open part of the support. -/

noncomputable section

open ConformalFibres Filter MeasureTheory Metric Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ConformalFibreStatements

variable {Ω X Y : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    [Nonempty X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → X} {F : X → Y}
    {m : Measure Y} [IsLocallyFiniteMeasure m] {R : Set X} {d s : ℝ}

section Regular

variable [TopologicalSpace Ω] [BorelSpace Ω] [P.IsOpenPosMeasure] [NoAtoms m]

/-- Theorem 1.1, image equivalence and the exact closure formula. -/
example (c : ChartBounds P π F R m) :
    ((P.map π).map F ≪ m.restrict (F '' R)) ∧
    (m.restrict (F '' R) ≪ (P.map π).map F) ∧
    ∀ᵐ y ∂(P.map π).map F,
      (condDistrib id F (P.map π) y).support = closure (R ∩ F ⁻¹' {y}) :=
  ⟨c.image_equivalence.1, c.image_equivalence.2, c.support_formula⟩

example (c : ChartBounds P π F univ m) :
    ∀ᵐ y ∂(P.map π).map F, (condDistrib id F (P.map π) y).support = F ⁻¹' {y} :=
  c.full_support_formula

end Regular

/-- The exact-dimensional conclusion on a regular chart. d is the output
dimension, p and p' are Hölder conjugates. Neither a posterior bound nor
the absolute continuity of the output is required as an input. -/
example {p p' : ℝ} {C C' r : ℝ≥0∞} {u v w : ℕ → ℝ≥0∞}
    (cuts : ∀ j : ℕ, StopLevel P π F m p (r ^ j) (w j) (C * (r ^ (-d * (1 / p'))) ^ j))
    (grid : ∀ j : ℕ, BallCover (P.map π) F (u j) (r ^ j) (v j) C')
    (hπ : Measurable π) (hF : Measurable F)
    (hpp : p.HolderConjugate p') (hr : 0 < r) (hr' : r < 1)
    (hC : C ≠ ∞) (hC' : C' ≠ ∞)
    (hu : LogScales r u) (hw : LogScales r w) (hv : LogScales r v)
    (hsrc : ExactDimension (P.map π) s) (hm : ExactDimension m d) (hds : d < s) :
    ∀ᵐ y ∂(P.map π).map F, ∀ᵐ x ∂condDistrib id F (P.map π) y, Tendsto
      (fun z : ℝ =>
        Real.log (condDistrib id F (P.map π) y (closedBall x z)).toReal / Real.log z)
      (𝓝[>] 0) (𝓝 (s - d)) :=
  conditional_exact_dimension cuts grid hπ hF hpp hr hr' hC hC' hu hw hv hsrc hm hds

variable [TopologicalSpace Ω] [BorelSpace Ω] [P.IsOpenPosMeasure] [NoAtoms m]
    {Ω' : Type*} [MeasurableSpace Ω']

/-- Test sources need only their ordinary dimensions and the estimates on
a contraction cut. Taking a sequence of t n up to the attractor dimension
minus d gives the local Hausdorff lower bound of Theorem 1.1. -/
example (c : ChartBounds P π F R m)
    (T : ℕ → X → X) (hT : ∀ i, range (T i) = π '' c.cylinder i)
    (hanti : ∀ i, ∃ K, AntilipschitzWith K (T i))
    (Q : ℕ → Measure Ω') [∀ n, IsFiniteMeasure (Q n)] (π' : ℕ → Ω' → X)
    (s' : ℕ → ℝ) (t : ℕ → ℝ≥0)
    (hsrc : ∀ n, ExactDimension ((Q n).map (π' n)) (s' n))
    (hcut : ∀ i n, CutBounds (Q n) (π' n) (F ∘ T i) m d)
    (ht : ∀ n, (t n : ℝ) < s' n - d) :
    ∀ᵐ y ∂(P.map π).map F, ∀ U : Set X, IsOpen U →
      (U ∩ (condDistrib id F (P.map π) y).support).Nonempty →
      (⨆ n, (t n : ℝ≥0∞)) ≤ dimH (U ∩ (condDistrib id F (P.map π) y).support) :=
  support_lower_by_source_dimensions c T hT hanti Q π' s' t hsrc hcut ht

end ConformalFibreStatements
