import LinearRate.Shift
import LinearRate.Centered

/-! Uniform finite-time estimates, with the same rank coefficient as in
the asymptotic bound. All measures are arbitrary measurable laws. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem uniform_tail (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 9 * halfRank D / ((n:ℝ) + 5/2) := by
  have hp : 0 < halfRank D := halfRank_pos D h
  have hh := centered_sum (by positivity : 0 ≤ 9 * halfRank D)
    (by norm_num : (1:ℝ)/2 < 3) (op.crossing_nonneg μ) (uniform_crossing D op μ hd h) n
  rw [show (n:ℝ) + 3 - 1/2 = n + 5/2 by ring] at hh
  exact hh

omit [MeasurableSpace X] in
theorem root_const (p : ℝ) :
    2 * Real.sqrt (9 * halfRank D * p) = 3 * Real.sqrt (2 * (D.dim ⊤ : ℝ) * p) := by
  have he : 9 * halfRank D * p = (3/2:ℝ)^2 * (2 * (D.dim ⊤ : ℝ) * p) := by
    unfold halfRank
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/2)]
  ring

theorem uniform_shift_tail (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ)
    {s : ℝ} (hs : 3 ≤ s) (ha : s^2 * potential D (op.iterate μ n) ≤ 9 * halfRank D) :
    op.remaining μ n ≤ 3 * Real.sqrt (2 * (D.dim ⊤ : ℝ) * op.crossingProbability μ n) -
      (s - 4/7) * op.crossingProbability μ n := by
  let p := fun i => op.crossingProbability μ (i+n)
  have hm : Antitone p := by
    intro i j hij
    exact op.crossing_antitone μ (D.measurable_crossings op hd) (Nat.add_le_add_right hij n)
  have ht : Summable p := (summable_nat_add_iff n).mpr (D.summable_crossing op μ hd)
  have hp (i : ℕ) : 0 ≤ p i := op.crossing_nonneg μ _
  have hs' : 0 < s := by linarith only [hs]
  have hb (i : ℕ) : p i ≤ 9 * halfRank D / ((i:ℝ) + s)^2 :=
    (crossing_le D op (op.iterate μ (i+n)) hd).trans (shifted_potential D op μ hd h n hs' ha i)
  have hC : 0 < 9 * halfRank D := mul_pos (by norm_num) (halfRank_pos D h)
  have hh := centered_cutoff hC hs hp hm ht hb
  unfold p at hh
  rw [Nat.zero_add, root_const] at hh
  exact hh

theorem uniform_current_tail (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ)
    (hv : 0 < potential D (op.iterate μ n)) :
    op.remaining μ n ≤ 3 * Real.sqrt (2 * (D.dim ⊤ : ℝ) * op.crossingProbability μ n) -
      (3 * Real.sqrt (halfRank D / potential D (op.iterate μ n)) - 4/7) *
        op.crossingProbability μ n := by
  have hA := halfRank_pos D h
  apply uniform_shift_tail D op μ hd h n
  · have hu : 1 ≤ halfRank D / potential D (op.iterate μ n) :=
      (one_le_div hv).mpr (potential_half D op (op.iterate μ n) hd)
    have hh := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_one] at hh
    linarith only [hh]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem uniform_corrected_tail (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 3 * Real.sqrt (2 * (D.dim ⊤ : ℝ) * op.crossingProbability μ n) -
      17/7 * op.crossingProbability μ n := by
  have ha : (3:ℝ)^2 * potential D (op.iterate μ n) ≤ 9 * halfRank D := by
    linarith only [potential_half D op (op.iterate μ n) hd]
  have hh := uniform_shift_tail D op μ hd h n le_rfl ha
  rw [show (3:ℝ) - 4/7 = 17/7 by norm_num] at hh
  exact hh

theorem uniform_square_tail (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ 18 * (D.dim ⊤ : ℝ) * op.crossingProbability μ n := by
  have hp := op.crossing_nonneg μ n
  have hh := (uniform_corrected_tail D op μ hd h n).trans
    (sub_le_self _ (mul_nonneg (by norm_num) hp))
  have hb := pow_le_pow_left₀ (op.remaining_nonneg μ n) hh 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hb
  linarith only [hb]

end LinearRate
