import VerticalPrediction.Averages
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries

/-!
# The one-third exponent from spectral certificates

The analytic input is stated for sample sizes given by powers below
3/2. The conclusion uses only the summability of the prediction risks.
-/

namespace VerticalPrediction

open Filter MeasureTheory
noncomputable section

lemma power_step {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : ℕ) :
    (1-r) / ((i:ℝ)+1)^r ≤ ((i:ℝ)+1)^(1-r) - (i:ℝ)^(1-r) := by
  have hi : 0 < (i:ℝ)+1 := by positivity
  have hs : -1 ≤ -1 / ((i:ℝ)+1) := by
    rw [le_div_iff₀ hi]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hb := rpow_one_add_le_one_add_mul_self hs (show 0 ≤ 1-r by linarith)
    (show 1-r ≤ 1 by linarith)
  rw [show 1 + -1 / ((i:ℝ)+1) = i / ((i:ℝ)+1) by field_simp; ring,
    Real.div_rpow (by positivity) hi.le, div_le_iff₀ (by positivity)] at hb
  have he : (1 + (1-r) * (-1 / ((i:ℝ)+1))) * ((i:ℝ)+1)^(1-r) =
      ((i:ℝ)+1)^(1-r) - (1-r) / ((i:ℝ)+1)^r := by
    rw [Real.rpow_sub hi, Real.rpow_one]
    field_simp
    ring
  linarith

lemma power_average {r C : ℝ} (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    {e : ℕ → ℝ} (he : ∀ i, e i ≤ C / ((i:ℝ)+1)^r) (m : ℕ) (hm : 0 < m) :
    average e m ≤ C / (1-r) * (1 / (m:ℝ)^r) := by
  have hd : 0 < 1-r := by linarith
  have h (i : ℕ) : e i ≤ C / (1-r) * (((i:ℝ)+1)^(1-r) - (i:ℝ)^(1-r)) := by
    refine (he i).trans ?_
    have hh := mul_le_mul_of_nonneg_left (power_step hr hr' i) (div_nonneg hc hd.le)
    refine le_trans (le_of_eq ?_) hh
    field_simp
  have hs := Finset.sum_le_sum (s := Finset.range m) (fun i _ => h i)
  rw [← Finset.mul_sum] at hs
  have heq := Finset.sum_range_sub (fun i => (i:ℝ)^(1-r)) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hd.ne', sub_zero] at heq
  rw [heq, Real.rpow_sub (by positivity : 0 < (m:ℝ)), Real.rpow_one] at hs
  rw [average, div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

lemma summable_power_averages {r C t : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hc : 0 ≤ C) (ht : 1 < t*r)
    {e : ℕ → ℝ} (he : ∀ i, e i ≤ C / ((i:ℝ)+1)^r) (hn : ∀ i, 0 ≤ e i) :
    Summable (fun n : ℕ => average e ⌈(n:ℝ)^t⌉₊) := by
  have hh := (Real.summable_one_div_nat_rpow.mpr ht).mul_left (C / (1-r))
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun i => div_nonneg (Finset.sum_nonneg fun j _ => hn j) (by positivity)) ?_
    ((summable_nat_add_iff 1).mpr hh))
  intro i
  have hpos : 0 < ((↑(i+1) : ℝ)^t) := by positivity
  have hm := Nat.ceil_pos.mpr hpos
  refine (power_average hr hr' hc he _ hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hc (by linarith))
  rw [Real.rpow_mul (by positivity : (0:ℝ) ≤ ↑(i+1))]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow hpos.le (Nat.le_ceil _) hr.le)

theorem one_third_atomic {μ : Measure ℝ} [IsFiniteMeasure μ] {e : ℕ → ℝ} {a C B : ℝ}
    (ha : 1/3 < a) (hc : 0 ≤ C) (hB : 0 ≤ B) (he0 : e 0 = 1)
    (hn : ∀ i, 0 ≤ e i) (he : ∀ i, e i ≤ C / ((i:ℝ)+1)^(2*a))
    (cert : ∀ t : ℝ, 1 < t → t < 3/2 → ∀ᶠ n : ℕ in atTop,
      Nonempty (Certificate μ e B n ⌈(n:ℝ)^t⌉₊)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 := by
  obtain ⟨r,hr,hq⟩ := exists_between (show (2:ℝ)/3 < min 1 (2*a)
    from lt_min (by norm_num) (by linarith))
  obtain ⟨hr',hra⟩ := lt_min_iff.mp hq
  have hr0 : 0 < r := by linarith
  obtain ⟨t,ht,ht'⟩ := exists_between (show 1/r < 3/2 by
    rw [div_lt_iff₀ hr0]; linarith)
  have ht1 : 1 < t := lt_trans ((lt_div_iff₀ hr0).mpr (by linarith)) ht
  refine certified_atomic hB hn he0 (cert t ht1 ht')
    (summable_power_averages hr0 hr' hc ((div_lt_iff₀ hr0).mp ht) ?_ hn)
  intro i
  exact (he i).trans (div_le_div_of_nonneg_left hc (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by simp) hra.le))

end
end VerticalPrediction
