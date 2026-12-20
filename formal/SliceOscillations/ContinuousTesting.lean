import SliceOscillations.ContinuousPanels

/-! Upper bounds hold simultaneously for all choices at a given
level. The one-sided bound needs only nonnegativity on the fibre. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.ContinuousTesting

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess ContinuousPanels Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞} {n k : ℕ}

theorem positive_gap {b : Word k → ℝ} {L : ℝ} (range : ∀ w, b w ∈ Icc 0 L)
    (v : Circle) (y : ℝ) (M : ℝ≥0∞) (n : ℕ) :
    (∑ w, realCount v y (cell w) n * b w) - (∑ w, expected v y M w * b w)
    ≤ L * excess v y M k n := by
  unfold excess
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← sub_mul,mul_comm L]
  exact mul_le_mul (le_max_left _ _) (range w).2 (range w).1 (le_max_right _ _)

theorem upper (law : AtValue v y M) {φ : ℂ → ℝ} (h : OnFibre v y φ)
    (pos : ∀ z ∈ slice v y, 0 ≤ φ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Word n → ℂ, Representatives v y x →
      evaluate v y x φ ≤ M.toReal * (∫ z, φ z ∂κ v y) + ε := by
  obtain ⟨L,pL,cap⟩ := ContinuousPanels.bound h
  have lim : Tendsto (fun m => (M.toReal + 1 + M.toReal) * r m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_nhdsWithin_iff.mp shrinks).1.const_mul (M.toReal + 1 + M.toReal))
  have half : 0 < ε / 2 := by positivity
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds half)).exists
  have sm : 0 < r m := mul_pos (by norm_num) (rad_pos m)
  obtain ⟨k,b,hb,close⟩ := ContinuousPanels.approx h sm
  have range (w : Word k) : b w ∈ Icc 0 L := by
    rcases hb w with e|⟨z,hz,e⟩
    · rw [e]
      exact ⟨le_rfl,pL⟩
    rw [e]
    exact ⟨pos z hz,(le_abs_self _).trans (cap z hz)⟩
  have limE : Tendsto (fun n => L * excess v y M k n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (PanelExcess.small law k).const_mul L
  have a := BoundedLipschitz.source_error law (integrable_test law h) b close
  filter_upwards [eventually_ge_atTop k,limE.eventually (gt_mem_nhds half),
    count_bound law.total.le law.finite (show (0:ℝ) < 1 by norm_num)] with n kn e top x hx
  have scale := mul_le_mul_of_nonneg_right (add_le_add top.le (le_refl M.toReal)) sm.le
  change (M.toReal + 1 + M.toReal) * r m < ε / 2 at hm
  change L * excess v y M k n < ε / 2 at e
  have left := (abs_le.mp (PanelSums.error hx kn b close)).2
  have right := (abs_le.mp a).1
  have middle := positive_gap range v y M n
  linarith

theorem shifted (law : AtValue v y M) {φ : ℂ → ℝ} (h : OnFibre v y φ)
    {L : ℝ} (cap : ∀ z ∈ slice v y, |φ z| ≤ L) {t : ℝ} (ht : |t| = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Word n → ℂ, Representatives v y x →
      t * (evaluate v y x φ - M.toReal * (∫ z, φ z ∂κ v y))
        ≤ L * (M.toReal - realCount v y univ n) + ε := by
  let ψ := fun z => L + t * φ z
  have hψ : OnFibre v y ψ :=
    ⟨measurable_const.add (measurable_const.mul h.measurable),
     continuousOn_const.add (continuousOn_const.mul h.continuous)⟩
  have nonneg (z : ℂ) (hz : z ∈ slice v y) : 0 ≤ ψ z := by
    have a : |t * φ z| ≤ L := by
      rw [abs_mul,ht,one_mul]
      exact cap z hz
    unfold ψ
    linarith [(abs_le.mp a).1]
  have expectedψ : (∫ z, ψ z ∂κ v y) = L + t * ∫ z, φ z ∂κ v y := by
    unfold ψ
    rw [integral_add (integrable_const _) ((integrable_test law h).const_mul _),
      integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
  filter_upwards [upper law hψ nonneg hε] with n u x hx
  have empirical : evaluate v y x ψ = L * realCount v y univ n + t * evaluate v y x φ := by
    unfold evaluate ψ
    rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,nsmul_eq_mul,count_formula]
    ring
  have a := u x hx
  rw [empirical,expectedψ] at a
  linarith

theorem signed (law : AtValue v y M) {φ : ℂ → ℝ} (h : OnFibre v y φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x : Word n → ℂ, Representatives v y x →
        |evaluate v y x φ - M.toReal * (∫ z, φ z ∂κ v y)| ≤
          L * (M.toReal - realCount v y univ n) + ε := by
  obtain ⟨L,pL,cap⟩ := ContinuousPanels.bound h
  refine ⟨L,pL,fun ε hε => ?_⟩
  filter_upwards [shifted law h cap (t := 1) (by norm_num) hε,
    shifted law h cap (t := -1) (by norm_num) hε] with n a b x hx
  exact abs_le.mpr ⟨by linarith [b x hx],by linarith [a x hx]⟩

end SliceOscillations.ContinuousTesting
