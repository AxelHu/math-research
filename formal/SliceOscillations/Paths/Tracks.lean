import SliceOscillations.Extrema

/-! The space of all limiting records keeps the direction. Its finite-window
definition is convenient both for compactness and for almost-everywhere inclusion
of the angular graph. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Tracks

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution

abbrev Space := Torus × (ℕ → ℝ)
abbrev Frame (d : ℕ) := Torus × (Fin d → ℝ)

def turn (n : ℕ) (x : Torus) := x + n • Rotation.shift

def move (n : ℕ) (p : Space) : Space := (turn n p.1,fun j => p.2 (n+j))

def take (d : ℕ) (p : Space) : Frame d := (p.1,fun j => p.2 j.val)

def graph (x : Torus) : Space := (x,fun i => Angles.phase (turn i x))

def zero (x : Torus) : Space := (x,0)

def trace (x : Torus) (a : ℕ → ℝ) (n : ℕ) := move n (x,a)

def views (x : Torus) (a : ℕ → ℝ) (d L : ℕ) : Set (Frame d) :=
  (fun n => take d (trace x a n)) '' Ici L

def hull (x : Torus) (a : ℕ → ℝ) : Set Space :=
  {p | ∀ d L, take d p ∈ closure (views x a d L)}

theorem turn_add (x : Torus) (m n : ℕ) :
    turn n (turn m x) = turn (m+n) x := by
  rw [turn,turn,turn,add_smul,add_assoc]

theorem move_add (p : Space) (m n : ℕ) :
    move n (move m p) = move (m+n) p := by
  exact Prod.ext (turn_add _ _ _) (funext fun i =>
    congrArg p.2 (Nat.add_assoc m n i).symm)

theorem move_graph (x : Torus) (n : ℕ) : move n (graph x) = graph (turn n x) :=
  Prod.ext rfl (funext fun i => congrArg Angles.phase (turn_add x n i).symm)

theorem move_zero (x : Torus) (n : ℕ) : move n (zero x) = zero (turn n x) := rfl

theorem continuous_turn (n : ℕ) : Continuous (turn n) :=
  continuous_id.add continuous_const

theorem continuous_move (n : ℕ) : Continuous (move n) :=
  ((continuous_turn n).comp continuous_fst).prodMk (continuous_pi fun i =>
    (continuous_apply (n+i)).comp continuous_snd)

theorem continuous_take (d : ℕ) : Continuous (take d) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.val).comp continuous_snd)

theorem measurable_graph : Measurable graph :=
  measurable_id.prodMk (measurable_pi_lambda _ fun i =>
    Angles.phase_meas.comp (continuous_turn i).measurable)

theorem continuous_zero : Continuous zero :=
  continuous_id.prodMk continuous_const

theorem closed (x : Torus) (a : ℕ → ℝ) : IsClosed (hull x a) := by
  simp only [hull,setOf_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_closure.preimage (continuous_take d)

end SliceOscillations.Paths.Tracks
