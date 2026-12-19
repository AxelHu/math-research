import AnalyticSpectrum.Uncross.Dimension

/-! Quantitative uncrossing. Incomparable pairs contribute at least one
unit to the squared-rank increase because the modular rank is integral.
Any approximate maximizer in an invariant feasible family therefore gives
a direct probability bound without a continuity estimate. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory

variable {X : Type*} [Lattice X]

def crossings (X : Type*) [Lattice X] : Set (X × X) :=
  {z | ¬ (z.1 ≤ z.2 ∨ z.2 ≤ z.1)}

namespace Dimension

variable (D : Dimension X)

theorem one_le_gain {z : X × X} (h : z ∈ crossings X) : 1 ≤ D.gain z := by
  have h₁ : ¬z.1 ≤ z.2 := fun he => h (Or.inl he)
  have h₂ : ¬z.2 ≤ z.1 := fun he => h (Or.inr he)
  have h₃ : z.1 ⊓ z.2 < z.1 :=
    lt_of_le_of_ne inf_le_left fun he => h₁ (inf_eq_left.mp he)
  have h₄ : z.1 ⊓ z.2 < z.2 :=
    lt_of_le_of_ne inf_le_right fun he => h₂ (inf_eq_right.mp he)
  have ha : (D.dim (z.1 ⊓ z.2) : ℝ) + 1 ≤ D.dim z.1 := by
    exact_mod_cast Nat.succ_le_of_lt (D.strict h₃)
  have hb : (D.dim (z.1 ⊓ z.2) : ℝ) + 1 ≤ D.dim z.2 := by
    exact_mod_cast Nat.succ_le_of_lt (D.strict h₄)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

variable [TopologicalSpace X] [MeasurableSpace X] [OrderClosedTopology X]
    [OpensMeasurableSpace (X × X)] (op : Operations X) (μ : ProbabilityMeasure X)

theorem crossing_bound (ht : Test D.score) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤
      (∫ x, D.score x ∂(op.uncross μ : Measure X)) - ∫ x, D.score x ∂(μ : Measure X) := by
  have hc : IsClosed {z : X × X | z.1 ≤ z.2 ∨ z.2 ≤ z.1} :=
    (isClosed_le continuous_fst continuous_snd).union (isClosed_le continuous_snd continuous_fst)
  have hm : MeasurableSet (crossings X) := hc.isOpen_compl.measurableSet
  let ρ := (μ : Measure X).prod (μ : Measure X)
  obtain ⟨hi, he⟩ := D.expected_gain op μ ht
  have h : (crossings X).indicator (fun _ => (1 : ℝ)) ≤ D.gain := by
    intro z
    by_cases hz : z ∈ crossings X
    · rw [Set.indicator_of_mem hz]
      exact D.one_le_gain hz
    · rw [Set.indicator_of_notMem hz]
      exact D.gain_nonneg z
  have hb := integral_mono ((integrable_const (μ := ρ) (1 : ℝ)).indicator hm) hi h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb.trans_eq he

theorem near_maximizer {F : Set (ProbabilityMeasure X)} {ε : ℝ}
    (ht : Test D.score) (hμ : μ ∈ F) (hm : ∀ ξ ∈ F, op.uncross ξ ∈ F)
    (h : ∀ ξ ∈ F, (∫ x, D.score x ∂(ξ : Measure X)) ≤
      (∫ x, D.score x ∂(μ : Measure X)) + ε) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤ ε := by
  apply (D.crossing_bound op μ ht).trans
  linarith [h _ (hm μ hμ)]

end Dimension

end AnalyticSpectrum.Uncross
