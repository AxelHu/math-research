import ChainDynamics.Witness
import ChainDynamics.Nearest

/-! Total variation is the supremum of event discrepancies. All finite
and infinite portions of the path have length at most the tent sum times
the variation between their endpoints. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology Finset

variable {X : Type*} [MeasurableSpace X]

def tv (μ ν : ProbabilityMeasure X) : ℝ :=
  sSup ((fun U : Set X => |(μ : Measure X).real U - (ν : Measure X).real U|) ''
    {U | MeasurableSet U})

theorem event_le_tv (μ ν : ProbabilityMeasure X) {U : Set X} (hU : MeasurableSet U) :
    |(μ : Measure X).real U - (ν : Measure X).real U| ≤ tv μ ν := by
  unfold tv
  refine le_csSup ?_ ⟨U, hU, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  have hi (ξ : ProbabilityMeasure X) : (ξ : Measure X).real u ≤ 1 := by
    simp
  have h₀ (ξ : ProbabilityMeasure X) : 0 ≤ (ξ : Measure X).real u := ENNReal.toReal_nonneg
  dsimp only
  rw [abs_le]
  constructor <;> linarith [hi μ, hi ν, h₀ μ, h₀ ν]

theorem tv_le {μ ν : ProbabilityMeasure X} {b : ℝ}
    (h : ∀ U : Set X, MeasurableSet U → |(μ : Measure X).real U - (ν : Measure X).real U| ≤ b) :
    tv μ ν ≤ b := by
  unfold tv
  refine csSup_le ?_ ?_
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  rintro _ ⟨U, hU, rfl⟩
  exact h U hU

theorem tv_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ tv μ ν :=
  (abs_nonneg _).trans (event_le_tv μ ν MeasurableSet.empty)

theorem tv_self (μ : ProbabilityMeasure X) : tv μ μ = 0 :=
  le_antisymm (tv_le (by intros; simp)) (tv_nonneg μ μ)

theorem tv_comm (μ ν : ProbabilityMeasure X) : tv μ ν = tv ν μ := by
  apply le_antisymm <;> apply tv_le <;> intro U hU <;> rw [abs_sub_comm] <;>
    exact event_le_tv _ _ hU

theorem tv_triangle (μ ν ξ : ProbabilityMeasure X) : tv μ ξ ≤ tv μ ν + tv ν ξ := by
  apply tv_le
  intro U hU
  exact (abs_sub_le _ _ _).trans (add_le_add (event_le_tv μ ν hU) (event_le_tv ν ξ hU))

variable [Lattice X] (op : Operations X) (μ : ProbabilityMeasure X)

namespace Operations

def movement (n : ℕ) := tv (op.iterate μ n) (op.iterate μ (n + 1))

theorem movement_le (n : ℕ) : op.movement μ n ≤ op.crossingProbability μ n := by
  apply tv_le
  intro U _
  rw [abs_sub_comm]
  exact op.event_movement μ n U

theorem segment_lower (n k : ℕ) :
    tv (op.iterate μ n) (op.iterate μ (k + n)) ≤ ∑ i ∈ range k, op.movement μ (i + n) := by
  induction k with
  | zero => simp [tv_self]
  | succ k ih =>
    rw [Nat.succ_add, sum_range_succ]
    exact (tv_triangle _ (op.iterate μ (k + n)) _).trans (add_le_add ih le_rfl)

end Operations

variable [OrderTop X] (D : Dimension X)

namespace Dimension

include op in
theorem nearest_tv (hd : Measurable D.dim) :
    ∃ (t : Finset X) (ν : ProbabilityMeasure X),
      Ordered (t : Set X) ∧ (t : Set X) ∈ ae (ν : Measure X) ∧
      tv μ ν = (μ : Measure X).real (t : Set X)ᶜ ∧
      (∀ (u : Finset X) (ξ : ProbabilityMeasure X), Ordered (u : Set X) →
        (u : Set X) ∈ ae (ξ : Measure X) → tv μ ν ≤ tv μ ξ) ∧
      ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤ 1 - (1 - tv μ ν) ^ 2 ∧
      tv μ ν ^ 2 ≤ ((D.dim ⊤ - 1 : ℕ) : ℝ) *
        ((μ : Measure X).prod (μ : Measure X)).real (crossings X) := by
  obtain ⟨t, ν, ht, hν, he, hmin, h₁, h₂⟩ := D.nearest_chain μ op hd
  have hl (u : Finset X) (ξ : ProbabilityMeasure X) (ho : Ordered (u : Set X))
      (hu : (u : Set X) ∈ ae (ξ : Measure X)) :
      (μ : Measure X).real (t : Set X)ᶜ ≤ tv μ ξ := by
    obtain ⟨U, hU, h⟩ := hmin u ξ ho hu
    exact h.trans (event_le_tv μ ξ hU)
  have heq := le_antisymm (tv_le he) (hl t ν ht hν)
  refine ⟨t, ν, ht, hν, heq, ?_⟩
  rw [heq]
  exact ⟨hl, h₁, h₂⟩

theorem segment_variation (hd : Measurable D.dim) (n k : ℕ) :
    tv (op.iterate μ n) (op.iterate μ (k + n)) ≤ (∑ i ∈ range k, op.movement μ (i + n)) ∧
    (∑ i ∈ range k, op.movement μ (i + n)) ≤ op.remaining μ n - op.remaining μ (k + n) ∧
    op.remaining μ n - op.remaining μ (k + n) ≤
      (tentSum (D.dim ⊤) : ℝ) * tv (op.iterate μ n) (op.iterate μ (k + n)) := by
  refine ⟨op.segment_lower μ n k, ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, sum_range_succ]
      linarith only [ih, op.movement_le μ (k + n),
        op.remaining_step μ (D.summable_crossing op μ hd) (k + n)]
  · obtain ⟨j, _, he⟩ := D.interval_witness op μ hd (Nat.le_add_left n k)
    exact he.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (event_le_tv _ _ (D.level_measurable hd j))) (Nat.cast_nonneg _))

theorem movement_summable (hd : Measurable D.dim) (n : ℕ) :
    Summable (fun i => op.movement μ (i + n)) := by
  apply Summable.of_nonneg_of_le (fun _ => tv_nonneg _ _)
    (fun i => op.movement_le μ (i + n))
  exact (summable_nat_add_iff n).mpr (D.summable_crossing op μ hd)

end Dimension

namespace ChainLimit

variable {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op μ ν s)

include h

omit [OrderTop X] in
theorem tv_le_remaining (n : ℕ) : tv (op.iterate μ n) ν ≤ op.remaining μ n :=
  tv_le fun U _ => h.event n U

theorem tail_variation (hd : Measurable D.dim) (n : ℕ) :
    tv (op.iterate μ n) ν ≤ (∑' i, op.movement μ (i + n)) ∧
      (∑' i, op.movement μ (i + n)) ≤ op.remaining μ n ∧
      op.remaining μ n ≤ (tentSum (D.dim ⊤) : ℝ) * tv (op.iterate μ n) ν := by
  have hs := D.movement_summable op μ hd n
  refine ⟨?_, ?_, ?_⟩
  · have ht : Tendsto (fun k => (∑' i, op.movement μ (i + n)) + op.remaining μ (k + n))
        atTop (𝓝 (∑' i, op.movement μ (i + n))) := by
      simpa only [Function.comp_def, add_zero] using
        (h.rate.comp (tendsto_add_atTop_nat n)).const_add (∑' i, op.movement μ (i + n))
    apply ge_of_tendsto' ht
    intro k
    exact (tv_triangle _ (op.iterate μ (k + n)) _).trans (add_le_add
      ((op.segment_lower μ n k).trans (hs.sum_le_tsum _ fun _ _ => tv_nonneg _ _))
      (h.tv_le_remaining _))
  · exact hs.tsum_le_tsum (fun i => op.movement_le μ (i + n))
      ((summable_nat_add_iff n).mpr (D.summable_crossing op μ hd))
  · obtain ⟨j, _, he⟩ := h.tail_witness D hd n
    exact he.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (event_le_tv _ _ (D.level_measurable hd j))) (Nat.cast_nonneg _))

theorem certified (hd : Measurable D.dim) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : D.rateConstant * op.crossingProbability μ n ≤ ε ^ 2) :
    tv (op.iterate μ n) ν ≤ ε := by
  apply (h.tv_le_remaining n).trans
  exact le_of_sq_le_sq ((D.remaining_square op μ hd n).trans hc) hε

end ChainLimit

end AnalyticSpectrum.Uncross
