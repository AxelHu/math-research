import LinearRate.TwoOrbit

/-! Joint form of both sharp bounds at a stated time, including the
classification of their equality cases from the initial law. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

include D in
theorem sharp_time (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.crossingProbability μ (n+1) ≤ op.crossingProbability μ n *
      (1 - Real.sqrt (op.crossingProbability μ n / 2))^2 ∧
    op.remaining μ n ≤ Real.sqrt (2 * op.crossingProbability μ n) := by
  refine ⟨?_, sharp_tail op μ D hd h n⟩
  change prob (op.iterate μ (n+1)) ≤ prob (op.iterate μ n) * stepFactor (prob (op.iterate μ n))
  rw [op.iterate_succ]
  exact sharp_step _ D op hd h

theorem sharp_time_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    (op.crossingProbability μ (n+1) = op.crossingProbability μ n *
      (1 - Real.sqrt (op.crossingProbability μ n / 2))^2 ↔ extremal (op.iterate μ n) D) ∧
    (op.remaining μ n = Real.sqrt (2 * op.crossingProbability μ n) ↔
      extremal (op.iterate μ n) D) := by
  refine ⟨?_, tail_equality op μ D hd h n⟩
  change (prob (op.iterate μ (n+1)) = prob (op.iterate μ n) *
    stepFactor (prob (op.iterate μ n))) ↔ _
  rw [op.iterate_succ]
  exact step_equality _ D op hd h

theorem future_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {n : ℕ} (hn : 0 < n) :
    (op.crossingProbability μ (n+1) = op.crossingProbability μ n *
      (1 - Real.sqrt (op.crossingProbability μ n / 2))^2 ↔ eventualEquality μ D) ∧
    (op.remaining μ n = Real.sqrt (2 * op.crossingProbability μ n) ↔
      eventualEquality μ D) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := sharp_time_equality μ D op hd h (k+1)
  rw [extremal_iterate μ D op hd h] at he
  exact he

theorem future_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.crossingProbability μ (n+1) = 0 ↔
      prob μ = 0 ∨ (internal D μ = 1 ∧ thinAtoms μ) := by
  change prob (op.iterate μ (n+1)) = 0 ↔ _
  induction n with
  | zero =>
    rw [op.iterate_succ, op.iterate_zero]
    constructor
    · intro hz
      rcases (internal_le D μ).eq_or_lt with hr | hr
      · exact Or.inr ⟨hr,(prob_full_zero μ D op hd h hr).mp hz⟩
      exact Or.inl ((zero_open μ D op hd h hr).mp hz)
    rintro (hz | ⟨hr,ht⟩)
    · exact zero_forward μ D op hd h hz
    exact (prob_full_zero μ D op hd h hr).mpr ht
  | succ n ih =>
    rw [← ih, op.iterate_succ μ (n+1)]
    have hb := after_first (op.iterate μ n) D op hd h
    rw [← op.iterate_succ] at hb
    rcases hb with hr | hz
    · exact zero_open _ D op hd h hr
    exact ⟨fun _ => hz, zero_forward _ D op hd h⟩

end LinearRate.RankTwo
