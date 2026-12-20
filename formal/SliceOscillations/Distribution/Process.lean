import SliceOscillations.Distribution.WindowLaw

/-! The exact counts have the full finite-window statistics of the
irrational rotation observed through projection length, jointly with
the direction, on one full set of observations. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Process

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles WindowLaw CountLaw Averages.Offsets Averages.Maximal

theorem transfer {v : Circle} {y : ℝ} (p : 0 < density v y)
    (h : Averages.Intervals.Law v y)
    (a : Tendsto (avg (Transfer.Graph.error v y)) atTop (𝓝 0))
    (l : WindowLaw.Law v (lengths v)) : WindowLaw.Law v (sample v y) := by
  obtain ⟨M,u,b⟩ := CountLaw.bounded p h
  intro d j φ c
  have t := Windows.track j (directions v) u b (CountLaw.distance p a) c
  exact AverageBound.pass t (l d j φ c)

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    0 < density (Circle.exp θ) y ∧ WindowLaw.Law (Circle.exp θ) (sample (Circle.exp θ) y) := by
  filter_upwards [CountLaw.all,Transfer.Hits.scalar,Transfer.Period.all,
    WindowLaw.real] with θ s a h l
  filter_upwards [s,ae_restrict_of_ae a,ae_restrict_of_ae h] with y p d i
  exact ⟨p.1,transfer p.1 i d l⟩

end SliceOscillations.Distribution.Process
