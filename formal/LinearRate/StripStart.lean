import LinearRate.StripLaw

/-! The initial law is uniform on all internal pairs. The equal-mass
orbit is a logistic recurrence, with the common initial mass set by d. -/

noncomputable section

namespace LinearRate.Strip

open AnalyticSpectrum.Uncross MeasureTheory Finset
open scoped ENNReal

def count (d : ℕ) : ℕ := 2 * (d/2)

theorem count_bounds {d : ℕ} (h : 2 ≤ d) :
    2 ≤ count d ∧ d-1 ≤ count d ∧ count d ≤ d := by
  unfold count
  omega

def cloud (d : ℕ) : Measure (X d) :=
  ∑ i : Fin (d/2), (Measure.dirac (a d i) + Measure.dirac (b d i))

theorem cloud_total (d : ℕ) : cloud d Set.univ = count d := by
  rw [cloud, Measure.finset_sum_apply]
  simp_rw [Measure.add_apply, measure_univ]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold count
  push_cast
  ring

theorem cloud_mass (d : ℕ) {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) :
    cloud d {x} = 1 := by
  have hs := measurableSet_singleton x
  rw [cloud, Measure.finset_sum_apply, sum_eq_single_of_mem i (mem_univ i)]
  · rw [Measure.add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    rcases hx with rfl | rfl <;> simp [ab d i i, (ab d i i).symm]
  intro j _ hj
  have ha : a d j ≠ a d i := fun h => hj (a_injective d h)
  have hb : b d j ≠ b d i := fun h => hj (b_injective d h)
  rw [Measure.add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rcases hx with rfl | rfl
  · simp [ha, (ab d i j).symm]
  simp [hb, ab d j i]

variable {d : ℕ} (h : 2 ≤ d)

def start : ProbabilityMeasure (X d) :=
  ⟨(count d : ℝ≥0∞)⁻¹ • cloud d, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, cloud_total]
    have hp : 0 < count d := lt_of_lt_of_le (by decide : 0 < 2) (count_bounds h).1
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (by finiteness)⟩

theorem start_mass {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) :
    mass d (start h) x = 1 / (count d : ℝ) := by
  change ((count d : ℝ≥0∞)⁻¹ • cloud d : Measure (X d)).real {x} = _
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, cloud_mass d hx, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

def law (n : ℕ) : ProbabilityMeasure (X d) := (op d).iterate (start h) n

def middle (d : ℕ) : ℕ → ℝ
  | 0 => 1 / (count d : ℝ)
  | n + 1 => middle d n - middle d n ^ 2

theorem middle_zero (d : ℕ) : middle d 0 = 1 / (count d : ℝ) := rfl

theorem recurrence (d n : ℕ) : middle d (n+1) = middle d n - middle d n ^ 2 := rfl

theorem law_mass (n : ℕ) {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) :
    mass d (law h n) x = middle d n := by
  induction n generalizing x with
  | zero => exact start_mass h hx
  | succ n ih =>
    have he : law h (n+1) = (op d).uncross (law h n) := (op d).iterate_succ (start h) n
    rw [he, middle_step d (law h n) hx, ih hx, ih (Or.inl rfl), ih (Or.inr rfl),
      recurrence, sq]

theorem crossing (n : ℕ) :
    (op d).crossingProbability (start h) n = (count d : ℝ) * middle d n ^ 2 := by
  change ((law h n : Measure (X d)).prod (law h n : Measure (X d))).real (crossings (X d)) = _
  rw [crossing_eq]
  have he (i : Fin (d/2)) : 2 * mass d (law h n) (a d i) * mass d (law h n) (b d i) =
      2 * middle d n ^ 2 := by
    rw [law_mass h n (i := i) (Or.inl rfl), law_mass h n (i := i) (Or.inr rfl)]
    ring
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold count
  push_cast
  ring

end LinearRate.Strip
