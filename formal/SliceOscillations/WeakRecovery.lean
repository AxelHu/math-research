import SliceOscillations.ContinuousTesting

/-! Weak recovery and exact upper limits of nonnegative continuous
tests, for arbitrary representatives in each hit cylinder. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.WeakRecovery

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess ContinuousPanels Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞}

theorem continuous_limit (law : AtValue v y M) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M))
    {x : (j : ℕ) → Word (i j) → ℂ} (hx : ∀ j, Representatives v y (x j))
    {φ : ℂ → ℝ} (h : OnFibre v y φ) :
    Tendsto (fun j => evaluate v y (x j) φ) atTop
      (𝓝 (M.toReal * ∫ z, φ z ∂κ v y)) := by
  obtain ⟨L,_,bound⟩ := ContinuousTesting.signed law h
  have b : Tendsto (fun j => realCount v y univ (i j)) atTop (𝓝 M.toReal) :=
    (ENNReal.tendsto_toReal law.finite).comp ht
  have err : Tendsto (fun j => L * (M.toReal - realCount v y univ (i j))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (b.const_sub M.toReal).const_mul L
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have half : 0 < ε/2 := by positivity
  filter_upwards [hi.eventually (bound _ half),err.eventually (gt_mem_nhds half)] with j a e
  rw [Real.dist_eq]
  exact (a (x j) (hx j)).trans_lt (by linarith)

theorem probability_limit (law : AtValue v y M) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M))
    {x : (j : ℕ) → Word (i j) → ℂ} (hx : ∀ j, Representatives v y (x j))
    {φ : ℂ → ℝ} (h : OnFibre v y φ) :
    Tendsto (fun j => (∑ w ∈ hit v y univ (i j), φ (x j w)) /
      (hit v y univ (i j)).card) atTop (𝓝 (∫ z, φ z ∂κ v y)) := by
  have b : Tendsto (fun j => realCount v y univ (i j)) atTop (𝓝 M.toReal) :=
    (ENNReal.tendsto_toReal law.finite).comp ht
  have pos : M.toReal ≠ 0 := (ENNReal.toReal_pos law.positive.ne' law.finite).ne'
  have t := (continuous_limit law hi ht hx h).div b pos
  rw [mul_div_cancel_left₀ _ pos] at t
  refine t.congr' (Eventually.of_forall fun j => ?_)
  change evaluate v y (x j) φ / realCount v y univ (i j) = _
  rw [count_formula,evaluate,mul_div_mul_left _ _ (by positivity)]

theorem test_limsup (law : AtValue v y M)
    {x : (n : ℕ) → Word n → ℂ} (hx : ∀ n, Representatives v y (x n))
    {φ : ℂ → ℝ} (h : OnFibre v y φ) (pos : ∀ z ∈ slice v y, 0 ≤ φ z) :
    limsup (fun n => evaluate v y (x n) φ) atTop = M.toReal * ∫ z, φ z ∂κ v y := by
  let u := fun n => evaluate v y (x n) φ
  let J := M.toReal * ∫ z, φ z ∂κ v y
  have a (ε : ℝ) (p : 0 < ε) : ∀ᶠ n in atTop, u n ≤ J + ε :=
    (ContinuousTesting.upper law h pos p).mono fun n hn => hn (x n) (hx n)
  have lower : ∀ᶠ n in atTop, 0 ≤ u n := by
    refine Eventually.of_forall fun n => mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun w hw => pos (x n w) (hx n w hw).1
  change limsup u atTop = J
  refine le_antisymm ?_ (le_limsup_of_le (isBoundedUnder_of_eventually_le (a 1 zero_lt_one)) ?_)
  · by_contra! lt
    have upper := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lower)
      (a ((limsup u atTop - J)/2) (by linarith))
    linarith
  intro b hb
  obtain ⟨i,strict,ht⟩ := law.attain
  have lim := continuous_limit law strict.tendsto_atTop ht (x := fun j => x (i j))
    (fun j => hx (i j)) h
  exact le_of_tendsto lim (strict.tendsto_atTop.eventually hb)

end SliceOscillations.WeakRecovery
