import SliceOscillations.Extrema.CompareTarget
import SliceOscillations.Extrema.TailOrder

/-! Window means of nondecreasing tests admit the same angular upper
bound for all starts and all lags, even outside any linear regime. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Upper

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Approximation ContinuousWindows TestBounds Visits.LocalControl

variable {d : ℕ} {v : Circle} {y : ℝ} {φ : Test d}

theorem all (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (c : Continuous φ) (m : Increasing φ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      sample v (CountLaw.sample v y) φ l s n < WindowLaw.joint l φ + ε := by
  obtain ⟨x,rfl⟩ := e.surjective v
  obtain ⟨M,h,_⟩ := CountLaw.bounded adm.1 adm.2
  have q : 0 < ε/3 := by positivity
  obtain ⟨g,u,t,b⟩ := CompareTarget.all h law c q
  obtain ⟨K,j⟩ := eventually_atTop.mp (TailOrder.eventual adm u t)
  filter_upwards [TestBounds.shift h (e x) c K q,ContinuousWindows.uniform x u c q]
    with n f z l s
  have v := TestBounds.compare (b := observed x g) (fun i => (h i).1) (e x) m l (s+K) n
    (fun i k => j i ((Nat.le_add_left K s).trans k))
  linarith [(abs_lt.mp (f l s)).2,(abs_lt.mp (z l (s+K))).2,(abs_le.mp (b l)).1]

end SliceOscillations.Extrema.Upper
