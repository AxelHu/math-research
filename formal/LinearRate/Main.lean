import LinearRate.Potential
import LinearRate.Scalar

/-! Linear dependence on the rank, for arbitrary measurable probability laws. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [MeasurableSpace X] [OrderTop X] (op : Operations X) (μ : ProbabilityMeasure X)

def scale : ℝ := ((D.dim ⊤ - 1 : ℕ) : ℝ)

omit [MeasurableSpace X] in
theorem scale_pos (h : 2 ≤ D.dim ⊤) : 0 < scale D :=
  Nat.cast_pos.mpr (by omega)

theorem potential_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n k : ℕ) :
    potential D (op.iterate μ (k+n)) ≤ 36 * scale D / ((k : ℝ) + 6)^2 := by
  let v := fun i => potential D (op.iterate μ (i+n))
  have hv (i : ℕ) : 0 ≤ v i := potential_nonneg D _
  have h0 : v 0 ≤ scale D := potential_le D op _ hd
  have hk (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      3 * (t * v i - scale D * (t^3 / 3)) ≤ 6 * (v i - v (i+1)) := by
    have hb := potential_tangent D op (op.iterate μ (i+n)) hd ht
    unfold v scale
    rw [show i+1+n = i+n+1 by omega, op.iterate_succ]
    linarith only [hb]
  have hy := quadratic_rate (scale_pos D h) (by norm_num : (0:ℝ) < 6) hv h0 hk k
  rw [show (6:ℝ)^2 = 36 by norm_num] at hy
  exact hy

theorem crossing_shifted (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n k : ℕ) :
    op.crossingProbability μ (k+n) ≤ (6:ℝ)^2 * scale D / ((k : ℝ) + 6)^2 := by
  rw [show (6:ℝ)^2 = 36 by norm_num]
  exact (crossing_le D op (op.iterate μ (k+n)) hd).trans (potential_rate D op μ hd h n k)

theorem crossing_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.crossingProbability μ n ≤ 36 * scale D / ((n : ℝ) + 6)^2 := by
  simpa only [Nat.add_zero, show (6:ℝ)^2 = 36 by norm_num] using
    crossing_shifted D op μ hd h 0 n

theorem tail_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 36 * scale D / ((n : ℝ) + 5) := by
  have hcut (k : ℕ) : op.crossingProbability μ k ≤ (6:ℝ)^2 * scale D / ((k : ℝ) + 6)^2 :=
    crossing_shifted D op μ hd h 0 k
  have hb := shifted_tail (by norm_num : (1:ℝ) < 6) (scale_pos D h)
    (op.crossing_nonneg μ) hcut n
  rw [show (6:ℝ)^2 = 36 by norm_num, show (n:ℝ) + 6 - 1 = n + 5 by ring] at hb
  exact hb

theorem tail_square (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ 144 * scale D * op.crossingProbability μ n := by
  let p := fun i => op.crossingProbability μ (i+n)
  have hm : Antitone p := by
    intro i j hij
    exact op.crossing_antitone μ (D.measurable_crossings op hd) (Nat.add_le_add_right hij n)
  have hs : Summable p := (summable_nat_add_iff n).mpr (D.summable_crossing op μ hd)
  have hp (i : ℕ) : 0 ≤ p i := op.crossing_nonneg μ _
  have hh := square_tail (by norm_num : (2:ℝ) ≤ 6) (scale_pos D h)
    hp hm hs (crossing_shifted D op μ hd h n)
  unfold p at hh
  rw [Nat.zero_add, show 4 * (6:ℝ)^2 = 144 by norm_num] at hh
  exact hh

end LinearRate
