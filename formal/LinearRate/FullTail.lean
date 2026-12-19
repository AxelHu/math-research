import LinearRate.Full
import LinearRate.Precise

/-! Effective-rank tail and limsup estimates. All bounds include the
initial time, arbitrary atoms, and the case of a vanishing tail. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Filter

variable {X : Type*} [Lattice X] (D : Dimension X)
  [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem full_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 9 * adjusted (D.dim ⊤) / ((n:ℝ) + 3/2) := by
  have hp := adjusted_pos h
  have hh := centered_sum (by positivity : 0 ≤ 9 * adjusted (D.dim ⊤))
    (by norm_num : (1:ℝ)/2 < 2) (op.crossing_nonneg μ) (full_crossing D op μ hd h) n
  rw [show (n:ℝ) + 2 - 1/2 = n + 3/2 by ring] at hh
  exact hh

theorem full_current_sum (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n k : ℕ)
    (hv : 0 < potential D (op.iterate μ n)) :
    op.remaining μ (k+n) ≤ 9 * adjusted (D.dim ⊤) /
      ((k:ℝ) + initialShift D (op.iterate μ n) - 1/2) := by
  let p := fun i => op.crossingProbability μ (i+n)
  let s := initialShift D (op.iterate μ n)
  have ha := adjusted_pos h
  have hs : 2 ≤ s := (initial_conditions D op _ hd h hv).1
  have hb (i : ℕ) : p i ≤ 9 * adjusted (D.dim ⊤) / ((i:ℝ) + s)^2 :=
    (crossing_le D op (op.iterate μ (i+n)) hd).trans (full_current D op μ hd h n i hv)
  have hh := centered_sum (by positivity : 0 ≤ 9 * adjusted (D.dim ⊤))
    (by linarith only [hs] : 1/2 < s) (fun i => op.crossing_nonneg μ (i+n)) hb k
  simpa only [Operations.remaining, Nat.add_assoc] using hh

theorem full_shift_cutoff (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ)
    {s : ℝ} (hs : 2 ≤ s)
    (ha : s^2 * potential D (op.iterate μ n) ≤ 9 * adjusted (D.dim ⊤)) :
    op.remaining μ n ≤ 2 * Real.sqrt (9 * adjusted (D.dim ⊤) * op.crossingProbability μ n)
      - penalty s * op.crossingProbability μ n := by
  let p := fun i => op.crossingProbability μ (i+n)
  have hm : Antitone p := by
    intro i j hij
    exact op.crossing_antitone μ (D.measurable_crossings op hd) (Nat.add_le_add_right hij n)
  have ht : Summable p := (summable_nat_add_iff n).mpr (D.summable_crossing op μ hd)
  have hp (i : ℕ) : 0 ≤ p i := op.crossing_nonneg μ _
  have hs' : 0 < s := by linarith only [hs]
  have hb (i : ℕ) : p i ≤ 9 * adjusted (D.dim ⊤) / ((i:ℝ) + s)^2 :=
    (crossing_le D op (op.iterate μ (i+n)) hd).trans (full_shift D op μ hd h n hs' ha i)
  have hC : 0 < 9 * adjusted (D.dim ⊤) := mul_pos (by norm_num) (adjusted_pos h)
  have hh := precise_cutoff hC hs hp hm ht hb
  unfold p at hh
  rw [Nat.zero_add] at hh
  exact hh

theorem full_current_cutoff (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ)
    (hv : 0 < potential D (op.iterate μ n)) :
    op.remaining μ n ≤ 2 * Real.sqrt (9 * adjusted (D.dim ⊤) * op.crossingProbability μ n)
      - penalty (initialShift D (op.iterate μ n)) * op.crossingProbability μ n := by
  obtain ⟨hs, ha⟩ := initial_conditions D op _ hd h hv
  exact full_shift_cutoff D op μ hd h n hs ha.le

theorem full_corrected_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ≤ 2 * Real.sqrt (9 * adjusted (D.dim ⊤) * op.crossingProbability μ n)
      - 7/5 * op.crossingProbability μ n := by
  have hh := full_shift_cutoff D op μ hd h n le_rfl (shift_two D op _ hd h)
  rw [show penalty 2 = 7/5 by norm_num [penalty]] at hh
  exact hh

theorem full_square_tail (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ 18 * effective (D.dim ⊤) * op.crossingProbability μ n := by
  have hp := op.crossing_nonneg μ n
  have ha := adjusted_pos h
  have hh := (full_corrected_tail D op μ hd h n).trans
    (sub_le_self _ (mul_nonneg (by norm_num) hp))
  have hb := pow_le_pow_left₀ (op.remaining_nonneg μ n) hh 2
  rw [mul_pow, Real.sq_sqrt (by positivity), adjusted] at hb
  linarith only [hb]

theorem vanishing (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ)
    (hv : potential D (op.iterate μ n) = 0) (k : ℕ) :
    potential D (op.iterate μ (k+n)) = 0 ∧
    op.crossingProbability μ (k+n) = 0 ∧ op.remaining μ (k+n) = 0 := by
  have he (i : ℕ) : potential D (op.iterate μ (i+n)) = 0 := by
    induction i with
    | zero => simpa only [Nat.zero_add] using hv
    | succ i ih =>
      have hh := full_contraction D op (op.iterate μ (i+n)) hd h
      rw [ih, mul_zero, zero_div] at hh
      rw [show i+1+n = i+n+1 by omega, op.iterate_succ]
      exact le_antisymm hh (potential_nonneg D _)
  have hp : op.crossingProbability μ (k+n) = 0 :=
    le_antisymm ((crossing_le D op (op.iterate μ (k+n)) hd).trans_eq (he k))
      (op.crossing_nonneg μ _)
  refine ⟨he k, hp, ?_⟩
  have hh := full_square_tail D op μ hd h (k+n)
  rw [hp, mul_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

theorem full_scaled (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    (n:ℝ)^2 * potential D (op.iterate μ n) ≤ 9 * adjusted (D.dim ⊤) ∧
    (n:ℝ) * op.remaining μ n ≤ 9 * adjusted (D.dim ⊤) ∧
    op.remaining μ n ^ 2 / op.crossingProbability μ n ≤ 18 * effective (D.dim ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · have hb := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+2)^2)).mp (full_potential D op μ hd h n)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n)
      (show (n:ℝ) ≤ n + 2 by linarith) 2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hh (potential_nonneg D _)).trans hb
  · have hb := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+3/2)).mp (full_tail D op μ hd h n)
    linarith only [hb, op.remaining_nonneg μ n]
  rcases (op.crossing_nonneg μ n).eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact mul_nonneg (by norm_num) (effective_pos h).le
  exact (div_le_iff₀ hp).mpr (full_square_tail D op μ hd h n)

theorem full_limsup (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) :
    limsup (fun n : ℕ => (n:ℝ)^2 * potential D (op.iterate μ n)) atTop ≤
      9 * adjusted (D.dim ⊤) ∧
    limsup (fun n : ℕ => (n:ℝ) * op.remaining μ n) atTop ≤ 9 * adjusted (D.dim ⊤) ∧
    limsup (fun n : ℕ => op.remaining μ n ^ 2 / op.crossingProbability μ n) atTop ≤
      18 * effective (D.dim ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n =>
      mul_nonneg (sq_nonneg (n:ℝ)) (potential_nonneg D (op.iterate μ n))))
      (Eventually.of_forall fun n => (full_scaled D op μ hd h n).1)
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n =>
      mul_nonneg (Nat.cast_nonneg n) (op.remaining_nonneg μ n)))
      (Eventually.of_forall fun n => (full_scaled D op μ hd h n).2.1)
  exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n =>
    div_nonneg (sq_nonneg (op.remaining μ n)) (op.crossing_nonneg μ n)))
    (Eventually.of_forall fun n => (full_scaled D op μ hd h n).2.2)

end LinearRate
