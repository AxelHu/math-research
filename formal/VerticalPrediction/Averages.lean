import VerticalPrediction.Transfer

/-!
# From weighted multiplier bounds to atomicity

The profile e contains squared errors, starting with e 0 = 1. A
certificate records a finite joint eigenfunction list, a forecast
and the two analytic estimates on multipliers and on the residual.
-/

namespace VerticalPrediction

open MeasureTheory Filter
noncomputable section

def average (e : ℕ → ℝ) (m : ℕ) := (∑ i ∈ Finset.range m, e i) / m

lemma average_lower {m : ℕ} (hm : 0 < m) {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    (h0 : e 0 = 1) : 1 / (m:ℝ) ≤ average e m := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← h0]
  exact Finset.single_le_sum (fun i _ => he i) (Finset.mem_range.mpr hm)

lemma weighted_difference (e : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i:ℝ)+1) * (e i - e (i+1))) =
      (∑ i ∈ Finset.range m, e i) - (m:ℝ) * e m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

variable {μ : Measure ℝ} {m : ℕ} {e : ℕ → ℝ}

theorem weighted_mass (hm : 0 < m) (a : Waves μ m)
    (hp : ∀ i : Fin m, a.mass i = e i.val - e (i.val+1)) :
    e m + (∑ i : Fin m, (((i.val:ℝ)+1) / m) * a.mass i) = average e m := by
  have h : (m:ℝ) ≠ 0 := by positivity
  simp_rw [hp, div_mul_eq_mul_div]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun i => ((i:ℝ)+1) * (e i - e (i+1))), weighted_difference, average]
  field_simp
  ring

structure Certificate (μ : Measure ℝ) (e : ℕ → ℝ) (B : ℝ) (n m : ℕ) where
  positive : 0 < m
  forecast : Forecast
  waves : Waves μ m
  profile : ∀ i : Fin m, waves.mass i = e i.val - e (i.val+1)
  multiplier : ℕ → Fin m → ℂ
  coeff : Fin m → forecast.Coeff
  integrable : ∀ j ∈ forecast.window, Integrable (forecast.residual n waves multiplier j) μ
  remainder : ∀ j ∈ forecast.window,
    (∫ x, forecast.residual n waves multiplier j x ∂μ) ≤ B * (e m + 1 / (m:ℝ))
  approximation : ∀ j ∈ forecast.window, ∀ i : Fin m,
    ‖packet forecast.frequencies (coeff i) j - multiplier j i‖ ^ 2 ≤
      B * (((i.val:ℝ)+1) / m)

variable [IsFiniteMeasure μ] {B : ℝ} {n : ℕ}

theorem Certificate.risk_bound (d : Certificate μ e B n m)
    (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i) (h0 : e 0 = 1) :
    d.forecast.risk μ n ≤ 8 * B * average e m := by
  have h := d.forecast.transfer n d.waves d.multiplier d.coeff
    (B * (e m + 1 / (m:ℝ))) (fun i => B * (((i.val:ℝ)+1) / m))
    d.integrable d.remainder d.approximation
  have hw := weighted_mass d.positive d.waves d.profile
  simp only [mul_assoc, ← Finset.mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left (average_lower d.positive he h0) hB,
    congrArg (fun t => B*t) hw]

theorem certified_atomic {sizes : ℕ → ℕ}
    (hB : 0 ≤ B) (he : ∀ i, 0 ≤ e i) (h0 : e 0 = 1)
    (hc : ∀ᶠ j in atTop, Nonempty (Certificate μ e B j (sizes j)))
    (hs : Summable (fun j => average e (sizes j))) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 := by
  classical
  obtain ⟨s,hs'⟩ := eventually_atTop.mp hc
  let d (j : ℕ) (h : s ≤ j) := Classical.choice (hs' j h)
  let p (j : ℕ) := if h : s ≤ j then (d j h).forecast else (d s le_rfl).forecast
  refine summable_risk_atomic (d s le_rfl).waves.preserves₂ p ?_
  apply (summable_nat_add_iff s).mp
  refine Summable.of_nonneg_of_le (fun j => Forecast.risk_nonneg _ _) ?_
    ((summable_nat_add_iff s).mpr (hs.mul_left (8*B)))
  intro j
  have hj : s ≤ j + s := by omega
  simp only [p, dif_pos hj]
  exact (d (j+s) hj).risk_bound hB he h0

end
end VerticalPrediction
