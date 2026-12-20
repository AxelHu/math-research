import SliceOscillations.Orbit.FrequentRuns

/-! Any start of a sufficiently long near-zero run escapes each
fixed linear range. Such runs nevertheless occur after arbitrarily late starts. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Escape

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages.Maximal

variable {a : ℕ → ℝ} {v : Circle}

theorem mean_lower (h : GrowingWindows.Law v a) (A : ℕ) {δ : ℝ}
    (p : δ < Angles.value id) :
    ∀ᶠ n in atTop, ∀ s ≤ A*n, δ < avg (fun i => a (i+s)) n := by
  let φ := fun z : Circle × (Fin 1 → ℝ) => z.2 0
  have c : Continuous φ := (continuous_apply 0).comp continuous_snd
  filter_upwards [h 1 φ c A _ (sub_pos.mpr p)] with n t s u
  have y := t (fun _ => 0) s (fun _ => u)
  have eq : WindowLaw.joint (fun _ => 0) φ = Angles.value id := by
    simp only [WindowLaw.joint,φ,spin,pow_zero,mul_one]
    rfl
  rw [eq] at y
  change |avg (fun i => a (i+s)) n - Angles.value id| < Angles.value id - δ at y
  linarith [(abs_lt.mp y).1]

theorem outside (h : GrowingWindows.Law v a) (A : ℕ) {δ : ℝ}
    (p : δ < Angles.value id) :
    ∀ᶠ n in atTop, ∀ s : ℕ, (∀ j < n, |a (s+j)| < δ) → A*n < s := by
  filter_upwards [mean_lower h A p,eventually_gt_atTop 0] with n t q s small
  by_contra! b
  apply not_le_of_gt (t s b)
  have a' : ∑ i ∈ Finset.range n, a (i+s) ≤ ∑ _i ∈ Finset.range n, δ := by
    refine Finset.sum_le_sum fun j u => ?_
    rw [Nat.add_comm]
    exact le_trans (le_abs_self _) (small j (Finset.mem_range.mp u)).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a'
  exact le_trans (mul_le_mul_of_nonneg_left a' (by positivity : 0 ≤ (n:ℝ)⁻¹))
    (inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0) δ).le

theorem first (h : GrowingWindows.Law v a) {δ : ℝ} (p : 0 < δ) (q : δ < Angles.value id)
    (u : Circle) :
    ∃ r : ℕ → ℕ, (∀ n, dist (v * spin (r n)) u < δ ∧ ∀ j < n, |a (r n+j)| < δ) ∧
      (∀ n s, dist (v * spin s) u < δ → (∀ j < n, |a (s+j)| < δ) → r n ≤ s) ∧
      (∀ A : ℕ, ∀ᶠ n in atTop, A*n < r n) := by
  classical
  have exist (n : ℕ) : ∃ s, dist (v * spin s) u < δ ∧ ∀ j < n, |a (s+j)| < δ := by
    obtain ⟨s,_,t⟩ := FrequentRuns.long h n 0 u p
    exact ⟨s,t⟩
  refine ⟨fun n => Nat.find (exist n),fun n => Nat.find_spec (exist n),
    fun n _ b f => Nat.find_min' (exist n) ⟨b,f⟩,fun A => ?_⟩
  filter_upwards [outside h A q] with n t
  exact t _ (Nat.find_spec (exist n)).2

end SliceOscillations.Orbit.Escape
