import ConditionalPowers.WeightedRefinement
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Averaging the minimum over eligible frequency stops. Each good
window can choose its own stop; the pointwise minimum is only taken
after the weighted cylinder average is formed. -/
namespace ConditionalPowers.LocalCriterion

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {P : Type*} [MeasurableSpace P]

/-- The averaged minimum is bounded by the cost of omitted mass and
the weighted local costs at their individually assigned stops. -/
theorem lintegral_stop_bound {I J : Type*} [Fintype J]
    (ν lost : Measure P) (window : J → Measure P) (w : J → ℝ≥0∞)
    (cost : I → P → ℝ≥0∞) (pick : J → I) (v : P → ℝ≥0∞) (M : ℝ≥0∞)
    (hν : ν ≤ lost+∑ j, w j • window j)
    (hM : ∀ x, v x ≤ M) (hBound : ∀ j x, v x ≤ cost (pick j) x) :
    (∫⁻ x, v x ∂ν) ≤ M*lost univ +
      ∑ j, w j*(∫⁻ x, cost (pick j) x ∂window j) := by
  refine (lintegral_mono' hν le_rfl).trans ?_
  rw [lintegral_add_measure,lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]
  apply add_le_add
  · exact (lintegral_mono hM).trans_eq (lintegral_const _)
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_right (lintegral_mono (hBound j)) _

/-- A geometric average decay implies an almost-everywhere geometric
rate at any strictly slower choice of decay constant. -/
theorem ae_geometric_of_integral (ν : Measure P) (v : ℕ → P → ℝ≥0∞)
    {A a b : ℝ≥0∞} (hA : A ≠ ∞) (hab : a < b) (hb : b < 1)
    (hv : ∀ n, AEMeasurable (v n) ν)
    (hMean : ∀ n : ℕ, (∫⁻ x, v n x ∂ν) ≤ A*a^n) :
    ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop, v n x < b^n := by
  let Bad n := {x : P | b^n ≤ v n x}
  have b0 : b ≠ 0 := (zero_le a |>.trans_lt hab).ne'
  have bTop : b ≠ ∞ := (hb.trans ENNReal.one_lt_top).ne
  have qlt : a/b < 1 := (ENNReal.div_lt_iff (Or.inl b0) (Or.inl bTop)).mpr (by simpa using hab)
  have bound (n : ℕ) : ν (Bad n) ≤ A*(a/b)^n := by
    refine (meas_ge_le_lintegral_div (hv n) (pow_ne_zero n b0) (ENNReal.pow_ne_top bTop)).trans ?_
    refine (ENNReal.div_le_div_right (hMean n) _).trans_eq ?_
    simp only [div_eq_mul_inv,mul_pow,ENNReal.inv_pow,mul_assoc]
  have H : (∑' n, ν (Bad n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum bound)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr qlt).ne')
  exact (ae_eventually_notMem H).mono fun _ h => h.mono fun _ hn => lt_of_not_ge hn

/-- Localized windows with omitted mass and a geometric average
yield a successful stop for almost every parameter at every large
frequency. The set of eligible relative scales may vary with frequency. -/
theorem ae_geometric_stop {I J : ℕ → Type*} [∀ n, Fintype (J n)] (ν : Measure P)
    (lost : ℕ → Measure P) (window : ∀ n, J n → Measure P) (w : ∀ n, J n → ℝ≥0∞)
    (cost : ∀ n, I n → P → ℝ≥0∞) (pick : ∀ n, J n → I n) (v : ℕ → P → ℝ≥0∞)
    (M : ℝ≥0∞) {A a b : ℝ≥0∞} (hA : A ≠ ∞) (hab : a < b) (hb : b < 1)
    (hv : ∀ n, AEMeasurable (v n) ν)
    (hν : ∀ n, ν ≤ lost n+∑ j, w n j • window n j)
    (hM : ∀ n x, v n x ≤ M) (hBound : ∀ n j x, v n x ≤ cost n (pick n j) x)
    (hMin : ∀ n x, ∃ i, cost n i x = v n x)
    (hBudget : ∀ n, M*lost n univ+∑ j, w n j*(∫⁻ x, cost n (pick n j) x ∂window n j) ≤ A*a^n) :
    ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop, ∃ i, cost n i x < b^n := by
  have E := ae_geometric_of_integral ν v hA hab hb hv <|
    fun n => (lintegral_stop_bound ν (lost n) (window n) (w n) (cost n) (pick n) (v n)
      M (hν n) (hM n) (hBound n)).trans (hBudget n)
  exact E.mono fun x hx => hx.mono fun n hn =>
    let ⟨i,hi⟩ := hMin n x
    ⟨i,hi ▸ hn⟩


/-- No measurable choice of a minimizer is needed. A nonempty finite
list of relative scales gives a measurable pointwise minimum, and
that minimum is attained at each parameter. -/
theorem ae_geometric_stop_of_finite_window_sums {I J : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] [∀ n, Fintype (J n)]
    (ν : Measure P) (lost : ℕ → Measure P) (window : ∀ n, J n → Measure P)
    (w : ∀ n, J n → ℝ≥0∞) (cost : ∀ n, I n → P → ℝ≥0∞) (pick : ∀ n, J n → I n)
    (M : ℝ≥0∞) {A a b : ℝ≥0∞} (hA : A ≠ ∞) (hab : a < b) (hb : b < 1)
    (hMeas : ∀ n i, AEMeasurable (cost n i) ν)
    (hν : ∀ n, ν ≤ lost n+∑ j, w n j • window n j)
    (hM : ∀ n i x, cost n i x ≤ M)
    (hBudget : ∀ n, M*lost n univ+∑ j, w n j*(∫⁻ x, cost n (pick n j) x ∂window n j) ≤ A*a^n) :
    ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop, ∃ i, cost n i x < b^n := by
  let v (n : ℕ) (x : P) := ⨅ i, cost n i x
  have hMin (n : ℕ) (x : P) : ∃ i, cost n i x = v n x := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (I n)) (fun i => cost n i x)
      Finset.univ_nonempty
    exact ⟨i, (le_iInf fun i' => hi i' (Finset.mem_univ _)).antisymm (iInf_le _ _)⟩
  apply ae_geometric_stop ν lost window w cost pick v M hA hab hb (fun n => AEMeasurable.iInf (hMeas n)) hν
    (fun n x => ?_) (fun n j x => iInf_le (fun i => cost n i x) (pick n j)) hMin hBudget
  obtain ⟨i,hi⟩ := hMin n x
  rw [←hi]
  exact hM n i x

end ConditionalPowers.LocalCriterion
