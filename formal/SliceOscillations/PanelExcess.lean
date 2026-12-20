import SliceOscillations.PanelSums

/-! At each fixed depth the sum of all positive mass discrepancies
vanishes. The negative discrepancies are controlled by the total mass. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.PanelExcess

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open PanelSums Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞} {n k : ℕ}

def expected (v : Circle) (y : ℝ) (M : ℝ≥0∞) {k : ℕ} (w : Word k) :=
  M.toReal * (κ v y (cell w)).toReal

def excess (v : Circle) (y : ℝ) (M : ℝ≥0∞) (k n : ℕ) :=
  ∑ w : Word k, max (realCount v y (cell w) n - expected v y M w) 0

theorem count_bound {U : Set ℂ} {A : ℝ≥0∞} (top : high v y U ≤ A)
    (fin : A ≠ ∞) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, realCount v y U n < A.toReal + ε := by
  have upper : high v y U < ENNReal.ofReal (A.toReal + ε) :=
    top.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt fin).mpr (lt_add_of_pos_right _ pos))
  filter_upwards [eventually_lt_of_limsup_lt upper] with n hn
  have finite : localBudget v U n y ≠ ∞ := by
    rw [real_form]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.lt_ofReal_iff_toReal_lt finite).mp hn

theorem small (law : AtValue v y M) (k : ℕ) :
    Tendsto (excess v y M k) atTop (𝓝 0) := by
  classical
  let E := fun (w : Word k) n => max (realCount v y (cell w) n - expected v y M w) 0
  have h (w : Word k) : Tendsto (E w) atTop (𝓝 0) := by
    have eq : high v y (cell w) = M * κ v y (cell w) := by
      simpa [Panels.panel] using
        (law.panels k {w}).2
    have fin := ENNReal.mul_ne_top law.finite (measure_ne_top (κ v y) (cell w))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [count_bound eq.le fin hε] with n hn
    rw [ENNReal.toReal_mul] at hn
    unfold E
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
    exact max_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr hn,hε⟩
  have lim := tendsto_finset_sum (f := E) (a := fun _ => 0) Finset.univ (fun w _ => h w)
  simpa only [Finset.sum_const_zero] using lim

theorem finite_estimate {ι : Type} [Fintype ι] (a b f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |(∑ i, a i * f i) - ∑ i, b i * f i| ≤
      (∑ i, b i) - (∑ i, a i) + 2 * ∑ i, max (a i - b i) 0 := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul]
  have bound := mul_le_mul_of_nonneg_left (hf i) (abs_nonneg (a i-b i))
  rw [mul_one] at bound
  refine bound.trans ?_
  rcases le_total (a i-b i) 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right h]
    linarith
  rw [abs_of_nonneg h,max_eq_left h]
  linarith

end SliceOscillations.PanelExcess
