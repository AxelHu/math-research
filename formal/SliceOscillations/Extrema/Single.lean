import SliceOscillations.Extrema.Range

/-! For scalar counts all long block means fill the interval from
zero to the angular mean. Above the essential maximum, large values
have zero upper density even on arbitrarily late blocks. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Single

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds Visits.LocalControl Visits.Threshold
open Averages.Maximal

variable {v : Circle} {y : ℝ}

def test : Test 1 := fun w => w.2 0

theorem continuous : Continuous test := (continuous_apply 0).comp continuous_snd

theorem increasing : Increasing test := fun _ _ _ _ h => h 0

theorem mean (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, (∀ s, BlockMath.block (CountLaw.sample v y) s n < Angles.value id + ε) ∧
      ∀ L : ℕ, ∀ z ∈ Icc 0 (Angles.value id), ∃ s ≥ L,
        |BlockMath.block (CountLaw.sample v y) s n - z| < ε := by
  have h := Range.all adm law continuous increasing
  have low : Lower.flat test = 0 := by simp [Lower.flat,test,ErgodicMean.mean]
  have top : WindowLaw.joint (fun _ => 0) test = Angles.value id := by
    simp only [WindowLaw.joint,test,spin,pow_zero,mul_one]
    rfl
  filter_upwards [h.2 ε p] with n b
  have q := b (fun _ => 0)
  rw [low,top] at q
  exact ⟨fun s => (q.1 s).2,q.2⟩

theorem excess (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, avg (fun i => Visits.Threshold.excess (CountLaw.sample v y (i+s))) n < ε := by
  let φ := fun w : Circle × (Fin 1 → ℝ) => Visits.Threshold.excess (w.2 0)
  have c : Continuous φ := Visits.Threshold.continuous.comp continuous
  have m : Increasing φ := fun _ _ _ _ g =>
    max_le_max le_rfl (sub_le_sub_right (g 0) _)
  have top : WindowLaw.joint (fun _ => 0) φ = Angles.value Visits.Threshold.excess := by
    simp only [WindowLaw.joint,φ,spin,pow_zero,mul_one]
    rfl
  filter_upwards [Upper.all adm law.fixed c m p] with n f s
  have q := f (fun _ => 0) s
  rw [top,Visits.Threshold.zero,zero_add] at q
  exact q

theorem sparse (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    {δ : ℝ} (q : Statistics.topLength < δ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, Visits.HighCounts.frequency (CountLaw.sample v y) δ s n < ε := by
  filter_upwards [excess adm law (mul_pos (sub_pos.mpr q) p)] with n g s
  exact lt_of_mul_lt_mul_left ((Visits.Threshold.dominates _ _ _ _).trans_lt (g s))
    (sub_pos.mpr q).le

end SliceOscillations.Extrema.Single
