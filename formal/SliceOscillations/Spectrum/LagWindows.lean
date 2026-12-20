import SliceOscillations.Spectrum.PowerEnvelope
import SliceOscillations.Spectrum.Radial
import SliceOscillations.Spectrum.Quadratic

/-! Each violating annulus captures a syndetic set of positive lags.
Its asymptotic frequency is exactly 1/(4·2ʳ). -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.LagWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Dyadic PerfectSupport Distribution

def selected (r k : ℕ) := Radial.radial k ∈ Icc (time r) (PowerEnvelope.scaleAt r)

theorem bounds (r : ℕ) : time r < PowerEnvelope.scaleAt r ∧ PowerEnvelope.scaleAt r ≤ π := by
  rw [time,PowerEnvelope.scaleAt,← div_div]
  constructor
  · exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (by linarith [Real.pi_pos] : 3 * π / 4 ≤ π)
    (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (by norm_num)))

theorem density (r : ℕ) :
    Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter
      fun k => Radial.radial k ∈ Icc (time r) (PowerEnvelope.scaleAt r)).card : ℝ) /
        (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 (1 / (4 * 2^r))) := by
  obtain ⟨h,b⟩ := bounds r
  have eq : (PowerEnvelope.scaleAt r - time r)/π = 1/(4*2^r) := by
    rw [PowerEnvelope.scaleAt,time]
    have p := Real.pi_pos
    field_simp
    ring
  rw [← eq]
  exact Radial.frequency (Dyadic.positive r).le h.le b

theorem positive {r k : ℕ} (u : selected r k) : 0 < k := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  have b : 0 < ‖(0:ℕ) • Rotation.shift‖ := lt_of_lt_of_le (Dyadic.positive r) u.1
  simp at b

theorem visits (r : ℕ) : Syndetic.BoundedGaps (selected r) := by
  let V := {x : Torus | ‖x‖ ∈ Ioo (time r) (PowerEnvelope.scaleAt r)}
  have op : IsOpen V := isOpen_Ioo.preimage continuous_norm
  obtain ⟨h,b⟩ := bounds r
  obtain ⟨t,a,c⟩ := exists_between h
  have pos : 0 < t := (Dyadic.positive r).trans a
  have w : ‖(t : Torus)‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr]
    · exact abs_of_pos pos
    rw [abs_of_pos pos,abs_of_pos Real.two_pi_pos]
    linarith
  have p : (t:Torus) ∈ V := by
    change ‖(t:Torus)‖ ∈ Ioo _ _
    rw [w]
    exact ⟨a,c⟩
  obtain ⟨M,u⟩ := Syndetic.visits op ⟨_,p⟩
  refine ⟨M,fun k => ?_⟩
  obtain ⟨n,i,j,m⟩ := u k
  exact ⟨n,i,j,m.1.le,m.2.le⟩

theorem often {U : Set Torus} (h : ¬ Summable (amplitudes U))
    {η : ℝ} (p : 0 < η) (K : ℝ) {V : Set Torus} (v : V ∈ 𝓝 (0:Torus)) :
    Syndetic.BoundedGaps (fun k => 0 < k ∧ k • Rotation.shift ∈ V ∧
      K < Loss.drop U (k • Rotation.shift) / ‖k • Rotation.shift‖ ^ (1+η)) := by
  obtain ⟨r,q,b⟩ := ((PowerEnvelope.frequent h p K).and_eventually (Annuli.inside v)).exists
  obtain ⟨M,u⟩ := visits r
  refine ⟨M,fun k => ?_⟩
  obtain ⟨n,i,j,m⟩ := u k
  exact ⟨n,i,j,positive m,b m,q _ m⟩

end SliceOscillations.Spectrum.LagWindows
