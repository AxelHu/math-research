import ChainDynamics.Asymptotic
import ChainDynamics.Step
import ChainDynamics.Nearest

/-! Sharp exponents. On this orbit the middle event attains the maximal
probability discrepancy both from the limit and across one step.
The minimum mass off a chain is half the remaining mass transfer. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Diamond

open MeasureTheory Filter Topology

def middle : Set X := {a} ∪ {b}

theorem middle_measurable : MeasurableSet middle :=
  (measurableSet_singleton a).union (measurableSet_singleton b)

theorem middle_mass (n : ℕ) : (law n : Measure X).real middle = 2 * r n := by
  have h : Disjoint ({a} : Set X) {b} := by simp [ab]
  rw [middle, measureReal_union h (measurableSet_singleton b)]
  change r n + mass (law n) b = _
  rw [symmetry, two_mul]

theorem limit_middle {ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op start ν s) : (ν : Measure X).real middle = 0 := by
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have ht : Tendsto (fun n : ℕ => 4 * r n) atTop (𝓝 0) := by
    simpa using tendsto_zero.const_mul 4
  apply ge_of_tendsto' ht
  intro n
  have he := h.event n middle
  rw [remaining_exact] at he
  change |(law n : Measure X).real middle - _| ≤ _ at he
  rw [middle_mass] at he
  linarith [(abs_le.mp he).1]

/-- The event supremum is attained, so no separability issue enters. -/
def errors (μ ν : ProbabilityMeasure X) : Set ℝ :=
  (fun U : Set X => |(μ : Measure X).real U - (ν : Measure X).real U|) ''
    {U | MeasurableSet U}

theorem distance_exact {ν : ProbabilityMeasure X} {s : Finset X} (h : ChainLimit op start ν s)
    (n : ℕ) : IsGreatest (errors (law n) ν) (2 * r n) := by
  constructor
  · refine ⟨middle, middle_measurable, ?_⟩
    dsimp only
    rw [middle_mass, limit_middle h, sub_zero, abs_of_pos (mul_pos (by norm_num) (bounds n).1)]
  · rintro _ ⟨U, _, rfl⟩
    exact (h.event n U).trans_eq (remaining_exact n)

theorem step_exact (n : ℕ) :
    IsGreatest (errors (law (n + 1)) (law n)) (op.crossingProbability start n) := by
  constructor
  · refine ⟨middle, middle_measurable, ?_⟩
    dsimp only
    rw [middle_mass, middle_mass, crossing, recurrence]
    have h : 2 * (r n - r n ^ 2) - 2 * r n ≤ 0 := by linarith [sq_nonneg (r n)]
    rw [abs_of_nonpos h]
    ring
  · rintro _ ⟨U, _, rfl⟩
    exact op.event_movement start n U

theorem chain_lower (n : ℕ) {s : Finset X} (ho : Ordered (s : Set X)) :
    r n ≤ (law n : Measure X).real (s : Set X)ᶜ := by
  by_cases ha : a ∈ s
  · have hb : b ∉ s := fun hb => incomparable (ho a ha b hb)
    rw [← symmetry n]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hb)
  · exact measureReal_mono (Set.singleton_subset_iff.mpr ha)

theorem chain_exact (n : ℕ) :
    (∃ s : Finset X, Ordered (s : Set X) ∧ (law n : Measure X).real (s : Set X)ᶜ = r n) ∧
      (∀ s : Finset X, Ordered (s : Set X) → r n ≤ (law n : Measure X).real (s : Set X)ᶜ) ∧
      r n ^ 2 = op.crossingProbability start n / 2 := by
  let s : Finset X := {a, (false, false), (true, true)}
  have hb : b ∉ s := by unfold s; decide
  have hc : (s : Set X)ᶜ = {b} := by
    ext ⟨p, q⟩
    change (p, q) ∉ s ↔ (p, q) = b
    unfold s
    cases p <;> cases q <;> decide
  refine ⟨⟨s, ?_, ?_⟩, fun _ ho => chain_lower n ho, ?_⟩
  · intro x hx y hy
    by_contra he
    rcases (cases_cross (x, y)).mp he with h | h
    · have hyb := congrArg Prod.snd h
      exact hb ((show y = b from hyb) ▸ (show y ∈ s from hy))
    · have hxb := congrArg Prod.fst h
      exact hb ((show x = b from hxb) ▸ (show x ∈ s from hx))
  · rw [hc]
    exact symmetry n
  · rw [crossing]
    ring

theorem distance_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * r n)) atTop (𝓝 2) := by
  have h := asymptotic.const_mul 2
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with n
  ring

/-- A single concrete orbit witnesses all three exponents. -/
theorem sharp_orbit :
    ∃ ν : ProbabilityMeasure X, ∃ s : Finset X, ChainLimit op start ν s ∧
      (∀ n : ℕ, IsGreatest (errors (law n) ν) (2 * r n) ∧
        1 / ((n : ℝ) + 1) ≤ 2 * r n ∧
        IsGreatest (errors (law (n + 1)) (law n)) (op.crossingProbability start n) ∧
        0 < op.crossingProbability start n ∧
        r n ^ 2 = op.crossingProbability start n / 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (2 * r n)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * op.crossingProbability start n) atTop (𝓝 2) := by
  obtain ⟨ν, s, h, _⟩ := D.variation_limit op start hd
  refine ⟨ν, s, h, ?_, distance_asymptotic, crossing_asymptotic⟩
  intro n
  refine ⟨distance_exact h n, lower_bound n, step_exact n, ?_, (chain_exact n).2.2⟩
  rw [crossing]
  exact mul_pos (by norm_num) (pow_pos (bounds n).1 _)

end AnalyticSpectrum.Uncross.Diamond
