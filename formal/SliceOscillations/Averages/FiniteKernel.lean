import SliceOscillations.Averages.AveragedEnergy

/-! A finite-width estimate. A box at the contraction scale, or a narrower
box, obeys the same geometric decay as the density itself. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.FiniteKernel

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Angular Projection Majorant Cancellation Shells
open Real

def factor (c : ℝ) := (2*π+1) * (1+c)

theorem pos {c : ℝ} (hc : 0 ≤ c) : 0 < factor c := by unfold factor; positivity

theorem crude {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    |raw d r - r⁻¹| ≤ (2*π+1) * r⁻¹ := by
  have a := Angular.bound hd hr
  rw [mean,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos] at a
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (inv_pos.mpr hr)]
  linarith

theorem fine {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    |raw d r - r⁻¹| ≤ (2*π+1) * (2*d) * (r⁻¹)^2 := by
  by_cases p : d ≤ r/2
  · refine (Angular.error hd p).2.trans ?_
    have a : 0 ≤ π * d * (r⁻¹)^2 := by positivity
    rw [div_eq_mul_inv]
    linarith
  refine (crude hd hr).trans ?_
  have a : r⁻¹ ≤ (2*d) * (r⁻¹)^2 := by
    field_simp
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem shell {n k : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (small : d ≤ c * radius n) {x y : Stream} (h : x ∈ together k y) (ne : x k ≠ y k) :
    |Projection.avg d (tiny.code x - tiny.code y) - kernel x y| ≤ factor c * cap n k := by
  have hr := lt_of_lt_of_le (by positivity : (0:ℝ) < _) (separation h ne)
  have b := Cancellation.upper h ne
  rw [Projection.radial,← dist_eq_norm,kernel,cap]
  unfold kernel at b
  by_cases kn : k < n
  · rw [if_pos kn]
    refine (fine hd hr).trans ?_
    have m : 2*d ≤ 2 * ((1+c) * radius n) :=
      mul_le_mul_of_nonneg_left (small.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rad_pos n).le))
        (by norm_num)
    have rp := rad_pos n
    refine (mul_le_mul (mul_le_mul_of_nonneg_left m (by positivity))
      (pow_le_pow_left₀ (by positivity) b 2) (by positivity) (by positivity)).trans ?_
    unfold factor radius scale
    have a : 0 ≤ (2*π+1) * (1+c) * ((125:ℝ)^k)^2 / 125^n := by positivity
    rw [div_eq_mul_inv] at a ⊢
    linarith only [a]
  rw [if_neg kn]
  exact (crude hd hr).trans (mul_le_mul
    (show 2*π+1 ≤ factor c by unfold factor; nlinarith [pi_pos]) b
    (by positivity) (pos hc).le)

theorem section_bound {n : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (small : d ≤ c * radius n) {x y : Stream} (ne : x ≠ y) :
    |Projection.avg d (Diffuse.difference (x,y)) - kernel x y| ≤ factor c * potential n y x := by
  obtain ⟨k,h,dk⟩ := disagreement ne
  exact (shell hd hc small h dk).trans
    (mul_le_mul_of_nonneg_left (Majorant.dominates n h dk) (pos hc).le)

end SliceOscillations.Averages.FiniteKernel
