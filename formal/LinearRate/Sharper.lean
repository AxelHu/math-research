import LinearRate.Main
import LinearRate.Clock
import LinearRate.Decrement

/-! Adaptive estimates starting at any iterate, followed by explicit
finite-time bounds with the uniform factor one half. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem adaptive_step (hd : Measurable D.dim) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n))
    (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    3 * (t * potential D (op.iterate μ (i+n)) - scale D * (t^3/3)) ≤
      clock g * (potential D (op.iterate μ (i+n)) -
        potential D (op.iterate μ (i+1+n))) := by
  have hp : op.crossingProbability μ (i+n) ≤ op.crossingProbability μ n :=
    op.crossing_antitone μ (D.measurable_crossings op hd) (by omega)
  rw [show i+1+n = i+n+1 by omega, op.iterate_succ]
  exact clock_tangent hg (fun _ hu =>
    balanced_tangent D op (op.iterate μ (i+n)) hd hg.le (hm.trans (factor_antitone hp)) hu) t ht

theorem current_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n)) (k : ℕ) :
    potential D (op.iterate μ (k+n)) *
      (clock g + (k:ℝ) * root (scale D) (potential D (op.iterate μ n))) ^ 2 ≤
      clock g ^ 2 * potential D (op.iterate μ n) := by
  have hh := current_quadratic (v := fun i => potential D (op.iterate μ (i+n)))
    (scale_pos D h) (clock_pos hg) (fun _ => potential_nonneg D _)
    (adaptive_step D op μ hd hg n hm) k
  simpa only [Nat.zero_add] using hh

theorem adaptive_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n)) (k : ℕ) :
    potential D (op.iterate μ (k+n)) ≤ clock g ^ 2 * scale D / ((k:ℝ) + clock g)^2 :=
  quadratic_rate (v := fun i => potential D (op.iterate μ (i+n)))
    (scale_pos D h) (clock_pos hg) (fun _ => potential_nonneg D _) (potential_le D op _ hd)
    (adaptive_step D op μ hd hg n hm) k

theorem adaptive_crossing (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n)) (k : ℕ) :
    op.crossingProbability μ (k+n) ≤ clock g ^ 2 * scale D / ((k:ℝ) + clock g)^2 :=
  (crossing_le D op (op.iterate μ (k+n)) hd).trans (adaptive_rate D op μ hd h hg n hm k)

theorem adaptive_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n)) (k : ℕ) :
    op.remaining μ (k+n) ≤ clock g ^ 2 * scale D / ((k:ℝ) + clock g - 1) := by
  have hk := clock_ge hg (hm.trans (factor_le _))
  have hh := shifted_tail (p := fun i => op.crossingProbability μ (i+n))
    (by linarith only [hk] : 1 < clock g) (scale_pos D h)
    (fun _ => op.crossing_nonneg μ _) (adaptive_crossing D op μ hd h hg n hm) k
  simpa only [Operations.remaining, Nat.add_assoc] using hh

theorem adaptive_square (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) {g : ℝ} (hg : 0 < g)
    (n : ℕ) (hm : g ≤ factor (op.crossingProbability μ n)) :
    op.remaining μ n ^ 2 ≤ 4 * clock g ^ 2 * scale D * op.crossingProbability μ n := by
  let p := fun i => op.crossingProbability μ (i+n)
  have hp : Antitone p := by
    intro i j hij
    exact op.crossing_antitone μ (D.measurable_crossings op hd) (Nat.add_le_add_right hij n)
  have hs : Summable p := (summable_nat_add_iff n).mpr (D.summable_crossing op μ hd)
  have h0 (i : ℕ) : 0 ≤ p i := op.crossing_nonneg μ _
  have hh := square_tail (clock_ge hg (hm.trans (factor_le _))) (scale_pos D h)
    h0 hp hs (adaptive_crossing D op μ hd h hg n hm)
  unfold p at hh
  rw [Nat.zero_add] at hh
  exact hh

theorem clock_half : clock (1/2) = 3 * Real.sqrt 2 := by norm_num [clock]

theorem clock_half_sq : clock (1/2) ^ 2 = 18 := by rw [clock_sq]; norm_num

theorem midpoint_rate (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    potential D (op.iterate μ n) ≤ 18 * scale D / ((n:ℝ) + 3 * Real.sqrt 2)^2 := by
  have hh := adaptive_rate D op μ hd h (by norm_num : (0:ℝ) < 1/2) 0 (factor_half _) n
  rw [Nat.add_zero, clock_half_sq, clock_half] at hh
  exact hh

theorem midpoint_crossing (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.crossingProbability μ n ≤ 18 * scale D / ((n:ℝ) + 3 * Real.sqrt 2)^2 :=
  (crossing_le D op (op.iterate μ n) hd).trans (midpoint_rate D op μ hd h n)

theorem midpoint_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 18 * scale D / ((n:ℝ) + 3 * Real.sqrt 2 - 1) := by
  have hh := adaptive_tail D op μ hd h (by norm_num : (0:ℝ) < 1/2) 0 (factor_half _) n
  rw [Nat.add_zero, clock_half_sq, clock_half] at hh
  exact hh

theorem midpoint_square_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ 72 * scale D * op.crossingProbability μ n := by
  have hh := adaptive_square D op μ hd h (by norm_num : (0:ℝ) < 1/2) n (factor_half _)
  rw [clock_half_sq, show (4:ℝ) * 18 = 72 by norm_num] at hh
  exact hh

end LinearRate
