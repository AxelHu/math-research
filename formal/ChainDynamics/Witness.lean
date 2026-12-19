import ChainDynamics.Step

/-! A converse using only rank events. A finite collection of events
witnesses the variation over every interval of the trajectory and the
remaining mass transfer to the limit, up to the integer budget bound. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]

namespace Dimension

variable (D : Dimension X)

def levelEvent (j : ℕ) : Set X := {x | (j : ℝ) < D.budget x}

theorem budget_measurable (hd : Measurable D.dim) : Measurable D.budget :=
  (D.rankR_measurable hd).mul (measurable_const.sub (D.rankR_measurable hd))

theorem level_measurable (hd : Measurable D.dim) (j : ℕ) : MeasurableSet (D.levelEvent j) :=
  measurableSet_lt measurable_const (D.budget_measurable hd)

omit [MeasurableSpace X] in
theorem budget_layers (x : X) :
    D.budget x = ∑ j ∈ range (tentSum (D.dim ⊤)), bit (D.levelEvent j) x := by
  let b := D.dim x * (D.dim ⊤ - D.dim x)
  have he : (b : ℝ) = D.budget x := by
    unfold b budget
    rw [Nat.cast_mul, Nat.cast_sub (D.strict.monotone le_top)]
  have hmax : b ≤ tentSum (D.dim ⊤) := by
    rw [tentSum_exact, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    have hr : (b : ℝ) * 4 ≤ (D.dim ⊤ : ℝ) ^ 2 := by linarith [D.budget_le x]
    exact_mod_cast hr
  have hf : (range (tentSum (D.dim ⊤))).filter (fun j => j < b) = range b := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le hmax
  have hv (j : ℕ) : bit (D.levelEvent j) x = if j < b then 1 else 0 := by
    have h : x ∈ D.levelEvent j ↔ j < b := by
      change (j : ℝ) < D.budget x ↔ _
      rw [← he, Nat.cast_lt]
    by_cases hj : j < b
    · rw [if_pos hj]
      exact Set.indicator_of_mem (h.mpr hj) _
    · rw [if_neg hj]
      exact Set.indicator_of_notMem (mt h.mp hj) _
  simp_rw [hv]
  rw [sum_boole, hf, card_range, he]

theorem expected_layers (hd : Measurable D.dim) (μ : ProbabilityMeasure X) :
    (∫ x, D.budget x ∂(μ : Measure X)) =
      ∑ j ∈ range (tentSum (D.dim ⊤)), (μ : Measure X).real (D.levelEvent j) := by
  have hi (j : ℕ) : Integrable (bit (D.levelEvent j)) (μ : Measure X) :=
    (integrable_const _).indicator (D.level_measurable hd j)
  simp_rw [D.budget_layers]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  exact sum_congr rfl fun j _ => bit_mass (D.level_measurable hd j) _

theorem budget_witness (hd : Measurable D.dim) (μ ν : ProbabilityMeasure X) :
    ∃ j ≤ tentSum (D.dim ⊤),
      (∫ x, D.budget x ∂(μ : Measure X)) - (∫ x, D.budget x ∂(ν : Measure X)) ≤
        (tentSum (D.dim ⊤) : ℝ) *
        ((μ : Measure X).real (D.levelEvent j) - (ν : Measure X).real (D.levelEvent j)) := by
  let F := tentSum (D.dim ⊤)
  let g := fun j => (μ : Measure X).real (D.levelEvent j) - (ν : Measure X).real (D.levelEvent j)
  obtain ⟨j, hj, hm⟩ := exists_max_image (range (F + 1)) g ⟨0, mem_range.mpr (Nat.zero_lt_succ F)⟩
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), ?_⟩
  rw [D.expected_layers hd, D.expected_layers hd, ← sum_sub_distrib]
  change ∑ i ∈ range F, g i ≤ (F : ℝ) * g j
  calc
    _ ≤ ∑ _i ∈ range F, g j := sum_le_sum fun i hi =>
      hm i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

variable (op : Operations X) (μ : ProbabilityMeasure X)

theorem budget_interval (hd : Measurable D.dim) {n m : ℕ} (hnm : n ≤ m) :
    op.remaining μ n - op.remaining μ m ≤
      (∫ x, D.budget x ∂(op.iterate μ n : Measure X)) -
        (∫ x, D.budget x ∂(op.iterate μ m : Measure X)) := by
  let b := fun k => ∫ x, D.budget x ∂(op.iterate μ k : Measure X)
  have h : Antitone (fun k => b k - op.remaining μ k) := by
    apply antitone_nat_of_succ_le
    intro k
    have hp : op.crossingProbability μ k ≤ b k - b (k + 1) := by
      unfold b
      rw [op.iterate_succ]
      exact D.measurable_crossing_bound op _ (D.measurable_crossings op hd) hd
    linarith only [hp, op.remaining_step μ (D.summable_crossing op μ hd) k]
  change _ ≤ b n - b m
  linarith only [h hnm]

theorem interval_witness (hd : Measurable D.dim) {n m : ℕ} (hnm : n ≤ m) :
    ∃ j ≤ tentSum (D.dim ⊤), op.remaining μ n - op.remaining μ m ≤
      (tentSum (D.dim ⊤) : ℝ) * ((op.iterate μ n : Measure X).real (D.levelEvent j) -
        (op.iterate μ m : Measure X).real (D.levelEvent j)) := by
  obtain ⟨j, hj, he⟩ := D.budget_witness hd (op.iterate μ n) (op.iterate μ m)
  exact ⟨j, hj, (D.budget_interval op μ hd hnm).trans he⟩

end Dimension

namespace ChainLimit

variable {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op μ ν s) (D : Dimension X)

include h

theorem tail_budget (hd : Measurable D.dim) (n : ℕ) :
    op.remaining μ n ≤ (∫ x, D.budget x ∂(op.iterate μ n : Measure X)) -
      (∫ x, D.budget x ∂(ν : Measure X)) := by
  let b := fun k => ∫ x, D.budget x ∂(op.iterate μ k : Measure X)
  let v := ∫ x, D.budget x ∂(ν : Measure X)
  let K := (D.dim ⊤ : ℝ) ^ 2 / 4
  have ht : Tendsto (fun k => b n - v + op.remaining μ k * (K + 1)) atTop (𝓝 (b n - v)) := by
    simpa using (h.rate.mul_const (K + 1)).const_add (b n - v)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with k hk
  have hb : op.remaining μ n - op.remaining μ k ≤ b n - b k := D.budget_interval op μ hd hk
  have he : |b k - v| ≤ op.remaining μ k * (K - 0) :=
    h.integral k _ 0 K (D.budget_measurable hd) D.budget_nonneg D.budget_le
  linarith only [hb, (abs_le.mp he).1]

theorem tail_witness (hd : Measurable D.dim) (n : ℕ) :
    ∃ j ≤ tentSum (D.dim ⊤), op.remaining μ n ≤
      (tentSum (D.dim ⊤) : ℝ) * ((op.iterate μ n : Measure X).real (D.levelEvent j) -
        (ν : Measure X).real (D.levelEvent j)) := by
  obtain ⟨j, hj, he⟩ := D.budget_witness hd (op.iterate μ n) ν
  exact ⟨j, hj, (h.tail_budget D hd n).trans he⟩

end ChainLimit

end AnalyticSpectrum.Uncross
