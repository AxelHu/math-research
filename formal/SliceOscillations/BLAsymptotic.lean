import SliceOscillations.BoundedLipschitz

/-! The error beyond the absolute mass difference tends uniformly to
zero over all representative choices. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.BLAsymptotic

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess BoundedLipschitz Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞}

def Uniform (v : Circle) (y : ℝ) (M : ℝ≥0∞) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x : Word n → ℂ, Representatives v y x →
      0 ≤ dBL v y M x - loss v y M n ∧ dBL v y M x - loss v y M n < ε

theorem uniform (law : AtValue v y M) : Uniform v y M := by
  intro ε pos
  have lim : Tendsto (fun k => (M.toReal + 1 + M.toReal) * r k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_nhdsWithin_iff.mp shrinks).1.const_mul (M.toReal + 1 + M.toReal))
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  have e := (PanelExcess.small law k).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
  filter_upwards [eventually_ge_atTop k,e,count_bound law.total.le law.finite
    (show (0:ℝ) < 1 by norm_num)] with n kn small top x hx
  obtain ⟨a,b⟩ := at_depth law kn hx
  have scale := mul_le_mul_of_nonneg_right
    (add_le_add top.le (le_refl M.toReal)) (radius_nonneg k)
  change (M.toReal + 1 + M.toReal) * r k < ε / 2 at hk
  change excess v y M k n < ε / 4 at small
  refine ⟨a,b.trans_lt ?_⟩
  linarith

theorem limit (law : AtValue v y M) {x : (n : ℕ) → Word n → ℂ}
    (hx : ∀ n, Representatives v y (x n)) :
    Tendsto (fun n => dBL v y M (x n) - loss v y M n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform law ε hε] with n h
  obtain ⟨a,b⟩ := h (x n) (hx n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg a]
  exact b

theorem recovering (law : AtValue v y M) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M))
    {x : (n : ℕ) → Word n → ℂ} (hx : ∀ n, Representatives v y (x n)) :
    Tendsto (fun j => dBL v y M (x (i j))) atTop (𝓝 0) := by
  have a := (limit law hx).comp hi
  have b : Tendsto (fun j => realCount v y univ (i j)) atTop (𝓝 M.toReal) :=
    (ENNReal.tendsto_toReal law.finite).comp ht
  have c : Tendsto (fun j => loss v y M (i j)) atTop (𝓝 0) := by
    simpa only [loss,sub_self,abs_zero] using (b.sub_const M.toReal).abs
  simpa only [Function.comp_def,sub_add_cancel,add_zero] using a.add c

theorem typical :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧ ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      CommonLaw.Typical v C ∧ ∀ᵐ y ∂volume.restrict (N v),
        let M := C * CommonLaw.density v y
        AtValue v y M ∧ Uniform v y M := by
  obtain ⟨C,hp,cap,angles⟩ := Main.common
  refine ⟨C,hp,cap,?_⟩
  filter_upwards [angles] with θ h
  exact ⟨h.1,h.2.mono fun _ law => ⟨law,uniform law⟩⟩

end SliceOscillations.BLAsymptotic
