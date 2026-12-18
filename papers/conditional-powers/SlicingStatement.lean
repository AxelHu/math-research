import ConditionalPowers

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace ConditionalPowers.IndependentSlicing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integrated upper bound in the projection, graph and set arguments,
stated for an arbitrary locally Lipschitz observation. -/
theorem fibre_upper [SecondCountableTopology X] {s : Set X} {k : ℕ}
    {f : X → Fin k → ℝ} (hf : LocallyLipschitzOn s f) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), dimH {x ∈ s | f x=y} ≤ dimH s-k :=
  Coarea.dimH_fibre_locally hf

/-- The dimension comparison can also be tested directly at the
Hausdorff-measure level. -/
theorem fibre_Hausdorff_null {s : Set X} {k : ℕ} {f : X → Fin k → ℝ}
    {C : ℝ≥0} (hf : LipschitzOnWith C f s) {q : ℝ} (hq : 0<q)
    (hs : μH[q+k] s=0) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), μH[q] {x ∈ s | f x=y}=0 :=
  Coarea.hausdorff_fibre_null hf hq hs

/-- The final measure-to-set equality, with precise remaining
hypotheses on the absolutely continuous laws and their conditionals. -/
theorem fibre_essSup_equality [SecondCountableTopology X] {s : Set X}
    {k : ℕ} {f : X → Fin k → ℝ} (hf : LocallyLipschitzOn s f)
    (η : ℕ → Measure (Fin k → ℝ)) (hη : ∀ n, η n≠0) (ha : ∀ n, η n ≪ volume)
    (ρ : ℕ → (Fin k → ℝ) → Measure X) [∀ n y, IsFiniteMeasure (ρ n y)]
    (d : ℕ → ℝ) (hρ : ∀ n, ∀ᵐ y ∂η n,
      ρ n y {x ∈ s | f x=y}≠0 ∧ ∀ᵐ z ∂ρ n y,
        Tendsto (fun r => Real.log ((ρ n y).real (ball z r)) / Real.log r) (𝓝[>] 0) (𝓝 (d n)))
    (hd : dimH s-k ≤ ⨆ n, ENNReal.ofReal (d n)) :
    essSup (fun y => dimH {x ∈ s | f x=y}) (volume : Measure (Fin k → ℝ)) = dimH s-k :=
  FibreMeasure.essSup_eq_of_approximants hf η hη ha ρ d hρ hd

/-- Finite graph values themselves, including mixed norms and inner
products, are covered by the upper bound for each fixed pin tuple. -/
theorem pinned_graph_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a n e : ℕ} (s : Set (Fin n → E)) (pins : Fin a → E)
    (edges : Fin e → GraphUpper.Edge E a n) :
    essSup (fun y => dimH {x ∈ s | GraphUpper.graph pins edges x=y})
      (volume : Measure (Fin e → ℝ)) ≤ dimH s-e :=
  GraphUpper.graph_essSup s pins edges

/-- The set-side graph bound under the actual finite-cover condition
used in the paper, including countably many compact pieces. This does
not assume a false general upper product law for Hausdorff dimension. -/
theorem pinned_graph_nt_minus_e {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a n e : ℕ} (s : ℕ → Set E) (t : ℝ≥0)
    (h : ∀ j, BoxProducts.coversAtMost (s j) t)
    (pins : Fin a → E) (edges : Fin e → GraphUpper.Edge E a n) :
    essSup (fun y => dimH {x : Fin n → E |
      (∀ i, x i ∈ ⋃ j,s j) ∧ GraphUpper.graph pins edges x = y})
      (volume : Measure (Fin e → ℝ)) ≤ (n:ℝ≥0∞)*t-e :=
  BoxProducts.graph_upper_on_countable_box_products s t h pins edges

#print axioms fibre_upper
#print axioms fibre_Hausdorff_null
#print axioms fibre_essSup_equality
#print axioms pinned_graph_upper
#print axioms pinned_graph_nt_minus_e

end ConditionalPowers.IndependentSlicing
