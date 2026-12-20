import SliceOscillations.Entropy.Criterion
import SliceOscillations.Entropy.FiniteViews
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-! Topological entropy vanishes on the whole forward orbit closure,
on the limiting hull and on every nonempty invariant subset. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Dynamics Paths Tracks Weyl.Optimal

variable {x : Torus} {y : ℝ}

def history (x : Torus) (y : ℝ) := Weyl.Windows.orbit (start x y)

theorem stable (x : Torus) (y : ℝ) : MapsTo (move 1) (history x y) (history x y) :=
  Weyl.Windows.move_mem _ _

theorem inhabited (x : Torus) (y : ℝ) : (history x y).Nonempty :=
  ⟨_,Weyl.Windows.visit _ 0⟩

theorem returns (h : Paths.Main.Good x y) (d : ℕ) :
    Small.Returns (move 1) (history x y) (Tracks.take d) := by
  intro ε a
  obtain ⟨k,p,t⟩ := Weyl.FrameReturns.all h d a
  refine ⟨k,p,?_⟩
  filter_upwards [t] with n b z m
  simp only [Small.view,FiniteViews.move_iterate]
  exact b z m

theorem all (h : Paths.Main.Good x y) : coverEntropy (move 1) (history x y) = 0 := by
  apply Criterion.zero (Q := Frame) (stable x y) (inhabited x y) Tracks.take
  intro U m
  obtain ⟨d,δ,p,b⟩ := FiniteViews.frame m
  exact ⟨d,(Weyl.Optimal.compact h).image (continuous_take d),returns h d,δ,p,b⟩

theorem subset (h : Paths.Main.Good x y) {F : Set Space} (s : F ⊆ history x y) (e : F.Nonempty) :
    coverEntropy (move 1) F = 0 :=
  le_antisymm ((coverEntropy_monotone (move 1) s).trans_eq (all h)) (coverEntropy_nonneg _ e)

theorem restrict (h : Paths.Main.Good x y) {F : Set Space} (s : F ⊆ history x y) (e : F.Nonempty)
    (m : MapsTo (move 1) F F) : coverEntropy (m.restrict (move 1) F F) univ = 0 :=
  (coverEntropy_restrict m).trans (subset h s e)

theorem limits (h : Paths.Main.Good x y) :
    coverEntropy (move 1) (Order.actual x y) = 0 :=
  subset h (fun _ m => Weyl.Windows.inside (p := start x y) m)
    ⟨_,Minimal.zero_inside h.1 h.2 (mem_range_self 0)⟩

theorem typical : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    coverEntropy (move 1) (history (θ:Torus) y) = 0 ∧
      coverEntropy (move 1) (Order.actual (θ:Torus) y) = 0 := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  exact ⟨all h,limits h⟩

end SliceOscillations.Entropy.Main
