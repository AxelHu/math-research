import LinearRate.TwoTwins
import ChainDynamics.Rate

/-! Sharp remaining tail and complete equality criterion in rank two,
with every time used as a possible new starting state. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [MeasurableSpace X]
  (op : Operations X) (μ : ProbabilityMeasure X)

def gap (n : ℕ) := Real.sqrt (2 * op.crossingProbability μ n) - op.remaining μ n

variable [OrderTop X] (D : Dimension X)

include D in
theorem gap_limit (hd : Measurable D.dim) : Tendsto (gap op μ) atTop (𝓝 0) := by
  have ht := (((D.summable_crossing op μ hd).tendsto_atTop_zero.const_mul 2).sqrt).sub
    (D.remaining_tendsto op μ hd)
  simpa only [mul_zero, Real.sqrt_zero, sub_zero] using ht

include D in
theorem gap_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    gap op μ (n+1) ≤ gap op μ n ∧
      (gap op μ (n+1) = gap op μ n ↔
        op.crossingProbability μ n = 0 ∨ twins D (op.iterate μ n)) := by
  have hl := root_step (op.iterate μ n) D op hd h
  have he := root_step_eq (op.iterate μ n) D op hd h
  unfold gap
  rw [op.remaining_step μ (D.summable_crossing op μ hd) n]
  have hc (k : ℕ) : op.crossingProbability μ k = prob (op.iterate μ k) := rfl
  rw [hc (n+1), hc n, op.iterate_succ]
  constructor
  · linarith only [hl]
  rw [← he]
  constructor <;> intro hu <;> linarith only [hu]

include D in
theorem sharp_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.remaining μ n ≤ Real.sqrt (2 * op.crossingProbability μ n) := by
  have ha : Antitone (gap op μ) := antitone_nat_of_succ_le
    (fun k => (gap_step op μ D hd h k).1)
  apply sub_nonneg.mp
  exact le_of_tendsto (gap_limit op μ D hd)
    ((eventually_ge_atTop n).mono (fun _ hk => ha hk))

include D in
theorem sharp_square (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ 2 * op.crossingProbability μ n := by
  have hh := pow_le_pow_left₀ (op.remaining_nonneg μ n) (sharp_tail op μ D hd h n) 2
  rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (op.crossing_nonneg μ n))] at hh

theorem twins_persist (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {n : ℕ}
    (ht : twins D (op.iterate μ n)) {k : ℕ} (hk : n ≤ k) :
    twins D (op.iterate μ k) := by
  induction k, hk using Nat.le_induction with
  | base => exact ht
  | succ k _ ih =>
    rw [op.iterate_succ]
    exact (twins_step _ D op hd h ih).1

theorem tail_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.remaining μ n = Real.sqrt (2 * op.crossingProbability μ n) ↔
      op.crossingProbability μ n = 0 ∨ twins D (op.iterate μ n) := by
  constructor
  · intro he
    have hl : 0 ≤ gap op μ (n+1) := sub_nonneg.mpr (sharp_tail op μ D hd h (n+1))
    have hz : gap op μ n = 0 := sub_eq_zero.mpr he.symm
    exact (gap_step op μ D hd h n).2.mp
      (le_antisymm (gap_step op μ D hd h n).1 (hz.le.trans hl))
  rintro (hz | ht)
  · refine le_antisymm (sharp_tail op μ D hd h n) ?_
    rw [hz, mul_zero, Real.sqrt_zero]
    exact op.remaining_nonneg μ n
  have he : ∀ k, n ≤ k → gap op μ k = gap op μ n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact ((gap_step op μ D hd h k).2.mpr
        (Or.inr (twins_persist op μ D hd h ht hk))).trans ih
  have hs : Tendsto (fun _ : ℕ => gap op μ n) atTop (𝓝 0) :=
    (gap_limit op μ D hd).congr' ((eventually_ge_atTop n).mono he)
  have hz : gap op μ n = 0 := tendsto_nhds_unique tendsto_const_nhds hs
  exact (sub_eq_zero.mp hz).symm

theorem square_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.remaining μ n ^ 2 = 2 * op.crossingProbability μ n ↔
      op.crossingProbability μ n = 0 ∨ twins D (op.iterate μ n) := by
  rw [← tail_equality op μ D hd h n]
  constructor
  · intro he
    rw [← he, Real.sqrt_sq (op.remaining_nonneg μ n)]
  intro he
  rw [he, Real.sq_sqrt (mul_nonneg (by norm_num) (op.crossing_nonneg μ n))]

end LinearRate.RankTwo
