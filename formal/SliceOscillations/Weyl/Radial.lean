import SliceOscillations.Weyl.Optimal

/-! Along a ray it is enough to compare the two endpoints. Coordinatewise
monotonicity is unnecessary for these observables. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Radial

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Scalars Proportions Scales

def Between (F : Space → ℝ) :=
  ∀ z : Torus, ∀ c ∈ Icc (0:ℝ) 1, F (draw c z) ∈ Icc (F (Tracks.zero z)) (F (Tracks.graph z))

def angular (F : Space → ℝ) := ∫ z, F (Tracks.graph z) ∂Stationary.base

def floorValue (F : Space → ℝ) := ∫ z, F (Tracks.zero z) ∂Stationary.base

variable {x : Torus} {y : ℝ} {F : Space → ℝ}

theorem zero (z : Torus) : draw 0 z = Tracks.zero z := by
  simp [draw,Tracks.zero]
  rfl

theorem one (z : Torus) : draw 1 z = Tracks.graph z := by simp [draw,Tracks.graph]

theorem integrable (h : Paths.Main.Good x y) (f : Continuous F) {c : ℝ}
    (u : c ∈ Optimal.scales x y) :
    Integrable (fun z => F (draw c z)) Stationary.base := by
  have k := Optimal.compact h
  have m := Extreme.on_hull (Tracks.closed _ _) u
  have i : Integrable F (Stationary.base.map (draw c)) := Uniform.integrable (μ := Extreme.fibre c) k m f
  exact i.comp_measurable (measurable_draw c)

theorem all (h : Paths.Main.Good x y) (f : Continuous F) (r : Between F) :
    Exact.Range (Optimal.start x y) F (floorValue F) (angular F) := by
  have d : Profile.value F 0 = floorValue F := by simp only [Profile.value,zero,floorValue]
  have e : Profile.value F 1 = angular F := by simp only [Profile.value,one,angular]
  rw [← d,← e]
  obtain ⟨u,v⟩ := endpoints h
  refine Optimal.given h f u v fun c m => ?_
  have a := integrable h f m
  constructor
  · apply integral_mono (integrable h f u) a
    intro z
    simp only [zero]
    exact (r z c m.1).1
  apply integral_mono a (integrable h f v)
  intro z
  simp only [one]
  exact (r z c m.1).2

end SliceOscillations.Weyl.Radial
