import SliceOscillations.Paths.Limits

/-! All limiting records are bounded coordinatewise by the projection length
record over the same direction. The bound holds at every point of the hull. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Order

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Visits.LocalControl Tracks Extrema

variable {x : Torus} {y : ℝ} {p : Space}

def actual (x : Torus) (y : ℝ) := hull x (CountLaw.sample (e x) y)

def Under (p : Space) : Prop :=
  ∀ i, p.2 i ∈ Icc 0 (Angles.phase (turn i p.1))

theorem current (h : Admissible (e x) y) (m : p ∈ actual x y) :
    p.2 0 ∈ Icc 0 (Angles.phase p.1) := by
  obtain ⟨s,b,u⟩ := Limits.extract (x := x) (a := CountLaw.sample (e x) y) m
  have c : Tendsto (fun j => CountLaw.sample (e x) y (s j)) atTop (𝓝 (p.2 0)) :=
    ((continuous_apply 0).comp continuous_snd).continuousAt.tendsto.comp u
  obtain ⟨_,a,_⟩ := CountLaw.bounded h.1 h.2
  refine ⟨ge_of_tendsto c (Eventually.of_forall fun j => (a (s j)).1),?_⟩
  refine ge_of_tendsto (Excess.point p.1) (Eventually.of_forall fun n => ?_)
  apply le_of_tendsto_of_tendsto c (((Excess.continuous n).tendsto _).comp ((continuous_fst.tendsto p).comp u))
  exact b.eventually (TailOrder.eventual h (Excess.continuous n) (Excess.strict n))

theorem under (h : Admissible (e x) y) (m : p ∈ actual x y) : Under p := by
  intro i
  exact current (x := x) (y := y) (p := move i p) h
    (Limits.forward (x := x) (a := CountLaw.sample (e x) y) m i)

theorem compact (h : Admissible (e x) y) : IsCompact (actual x y) := by
  have prod : IsCompact {a : ℕ → ℝ | ∀ i, a i ∈ Icc (0:ℝ) 25} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Icc (0:ℝ) 25) fun _ => isCompact_Icc
  refine (isCompact_univ.prod prod).of_isClosed_subset (Tracks.closed _ _) ?_
  intro p m
  refine ⟨mem_univ _,fun i => ?_⟩
  exact ⟨(under h m i).1,(under h m i).2.trans (Angles.bound _).2⟩

end SliceOscillations.Paths.Order
