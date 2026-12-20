import SliceOscillations.Weyl.Exact
import SliceOscillations.Weyl.Profile

/-! The extremal stationary window means can be computed by varying only
the scale of a single angular graph. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Optimal

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Scalars Proportions Scales Distribution

def start (x : Torus) (y : ℝ) : Space := (x,CountLaw.sample (e x) y)

def scales (x : Torus) (y : ℝ) := allowed (Order.actual x y)

variable {x : Torus} {y : ℝ} {F : Space → ℝ} {a b : ℝ}

theorem compact (h : Paths.Main.Good x y) : IsCompact (Windows.orbit (start x y)) := by
  obtain ⟨_,b,_⟩ := CountLaw.bounded h.1.1 h.1.2
  exact Windows.compact b

theorem given (h : Paths.Main.Good x y) (f : Continuous F)
    (u : a ∈ scales x y) (v : b ∈ scales x y)
    (r : ∀ c ∈ scales x y, Profile.value F c ∈ Icc (Profile.value F a) (Profile.value F b)) :
    Exact.Range (start x y) F (Profile.value F a) (Profile.value F b) := by
  have k := compact h
  refine Exact.all k f ?_ (Extreme.on_hull (Tracks.closed _ _) u)
    (Extreme.on_hull (Tracks.closed _ _) v) (Profile.fibre f _) (Profile.fibre f _)
  intro μ i m
  exact Profile.bounds h.1 m f (Uniform.integrable k m f) r

theorem full (h : Paths.Main.Good x y) (f : Continuous F) :
    ∃ a ∈ scales x y, ∃ b ∈ scales x y,
      (∀ c ∈ scales x y, Profile.value F c ∈ Icc (Profile.value F a) (Profile.value F b)) ∧
      Exact.Range (start x y) F (Profile.value F a) (Profile.value F b) := by
  have k : IsCompact (scales x y) := Scales.compact (Tracks.closed _ _)
  have d : (scales x y).Nonempty := ⟨0,(endpoints h).1⟩
  have q := Profile.continuous (Order.compact h.1) f
  obtain ⟨a,u,l⟩ := k.exists_isMinOn d q
  obtain ⟨b,v,g⟩ := k.exists_isMaxOn d q
  have r : ∀ c ∈ scales x y, Profile.value F c ∈ Icc (Profile.value F a) (Profile.value F b) :=
    fun _ m => ⟨l m,g m⟩
  exact ⟨a,u,b,v,r,given h f u v r⟩

end SliceOscillations.Weyl.Optimal
