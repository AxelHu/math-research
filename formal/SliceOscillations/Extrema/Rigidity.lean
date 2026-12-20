import SliceOscillations.Extrema.Defect

/-! A near-maximal sum of coordinate means forces the full angular
window law, even for nonmonotone tests. A near-zero sum forces the
zero-vector law. Each assertion is uniform in unrestricted lags. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Rigidity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds Visits.LocalControl

variable {d : ℕ} {v : Circle} {y : ℝ} {φ : Test d}

theorem quantitative (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      |sample v (CountLaw.sample v y) φ l s n - WindowLaw.joint l φ| <
        ε + C * Defect.gap v (CountLaw.sample v y) l s n ∧
      |sample v (CountLaw.sample v y) φ l s n - Lower.flat φ| <
        ε + C * sample v (CountLaw.sample v y) SumTest.total l s n := by
  obtain ⟨M,b,_⟩ := CountLaw.bounded adm.1 adm.2
  obtain ⟨C,u,h⟩ := Compensation.exists_bound M c (half_pos p)
  refine ⟨C,u,?_⟩
  simpa only [add_halves] using Defect.both adm law b c h u (half_pos p)

theorem tolerance (C : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ε/2 + C*δ < ε := by
  let f := fun t : ℝ => ε/2 + C*t
  have c : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have b : f 0 < ε := by simp only [f,mul_zero,add_zero]; exact half_lt_self p
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < ε := c.continuousWithinAt.eventually (gt_mem_nhds b)
  have q : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (q.and g).exists

def TestAt (v : Circle) (a : ℕ → ℝ) (φ : Test d) (ε δ : ℝ) (n : ℕ) : Prop :=
  ∀ (l : Fin d → ℕ) (s : ℕ),
    (Defect.gap v a l s n < δ → |sample v a φ l s n - WindowLaw.joint l φ| < ε) ∧
    (sample v a SumTest.total l s n < δ → |sample v a φ l s n - Lower.flat φ| < ε)

theorem near (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, TestAt v (CountLaw.sample v y) φ ε δ n := by
  obtain ⟨C,u,g⟩ := quantitative adm law c (half_pos p)
  obtain ⟨δ,t,b⟩ := tolerance C p
  refine ⟨δ,t,?_⟩
  filter_upwards [g] with n h l s
  constructor
  · intro r
    exact ((h l s).1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left r.le u) _)).trans b
  intro r
  exact ((h l s).2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left r.le u) _)).trans b

end SliceOscillations.Extrema.Rigidity
