import SliceOscillations.Paths.Fibres
import SliceOscillations.Paths.GraphLaw

/-! Every nonempty closed forward invariant set contains the zero section.
The angular graph is in the hull at almost every angle. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Minimal

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl

variable {x : Torus} {y : ℝ} {X Y : Set Space}

def Stable (Y : Set Space) : Prop := ∀ p ∈ Y, move 1 p ∈ Y

theorem all_steps (h : Stable Y) {p : Space} (m : p ∈ Y) (k : ℕ) : move k p ∈ Y := by
  induction k with
  | zero =>
    simpa only [move,turn,zero_smul,add_zero,zero_add,Prod.mk.eta] using
      (show (p.1,p.2) ∈ Y from m)
  | succ k ih => exact move_add p k 1 ▸ h _ ih

theorem contains (b : ∀ p ∈ X, Order.Under p)
    (sub : Y ⊆ X) (ne : Y.Nonempty) (c : IsClosed Y) (f : Stable Y) :
    range Tracks.zero ⊆ Y := by
  obtain ⟨p,m⟩ := ne
  rintro _ ⟨z,rfl⟩
  obtain ⟨s,_,t⟩ := Fibres.together p.1 z
  exact c.mem_of_tendsto (t _ (b p (sub m)) rfl)
    (Eventually.of_forall fun j => all_steps f m (s j))

theorem closed_zero : IsClosed (range Tracks.zero) :=
  (isCompact_range continuous_zero).isClosed

theorem stable_zero : Stable (range Tracks.zero) := by
  rintro _ ⟨z,rfl⟩
  exact ⟨turn 1 z,rfl⟩

theorem stable (x : Torus) (y : ℝ) : Stable (Order.actual x y) :=
  fun _ h => Limits.forward h 1

theorem zero_inside (h : Admissible (e x) y)
    (law : WindowLaw.Law (e x) (CountLaw.sample (e x) y)) :
    range Tracks.zero ⊆ Order.actual x y := by
  obtain ⟨z,m⟩ := (GraphLaw.all law).exists
  exact contains (fun _ => Order.under h) (Subset.refl _) ⟨_,m⟩
    (Tracks.closed _ _) (stable _ _)

theorem generic (h : Admissible (e x) y)
    (law : WindowLaw.Law (e x) (CountLaw.sample (e x) y)) :
    ∀ᶠ z in residual Torus, {p ∈ Order.actual x y | p.1 = z} = {Tracks.zero z} := by
  filter_upwards [Fibres.flat_fibres h] with z u
  refine Subset.antisymm (fun p m => u p m.1 m.2) ?_
  rintro p rfl
  exact ⟨zero_inside h law (mem_range_self z),rfl⟩

theorem double (law : WindowLaw.Law (e x) (CountLaw.sample (e x) y)) :
    ∀ᵐ z : Torus, Tracks.graph z ∈ Order.actual x y ∧ Tracks.graph z ≠ Tracks.zero z := by
  filter_upwards [GraphLaw.all law,LengthLaw.pos] with z m b
  refine ⟨m,fun h => b.ne' ?_⟩
  have u := congrArg (fun p : Space => p.2 0) h
  simpa only [Tracks.graph,Tracks.zero,turn,zero_smul,add_zero,Pi.zero_apply] using u

end SliceOscillations.Paths.Minimal
