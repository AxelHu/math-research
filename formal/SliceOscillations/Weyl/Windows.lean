import SliceOscillations.Scalars

/-! All starting positions are allowed. A bound on the original scalar
record makes the entire forward orbit relatively compact. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Windows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Extrema.BlockMath Averages.Maximal

def orbit (p : Space) := closure (range fun i => move i p)

def sequence (p : Space) (F : Space → ℝ) (n : ℕ) := F (move n p)

def mean (p : Space) (F : Space → ℝ) (s n : ℕ) :=
  block (sequence p F) s n

def obs (n : ℕ) (F : Space → ℝ) (p : Space) := avg (sequence p F) n

theorem compact {p : Space} {B : ℝ} (h : ∀ i, p.2 i ∈ Icc 0 B) :
    IsCompact (orbit p) := by
  have prod : IsCompact {a : ℕ → ℝ | ∀ i, a i ∈ Icc (0:ℝ) B} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Icc (0:ℝ) B) fun _ => isCompact_Icc
  have c := (isCompact_univ (X := Torus)).prod prod
  refine c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
  rintro _ ⟨n,rfl⟩
  exact ⟨mem_univ _,fun j => h (n+j)⟩

theorem visit (p : Space) (n : ℕ) : move n p ∈ orbit p :=
  subset_closure (mem_range_self n)

theorem move_mem (p : Space) (n : ℕ) : MapsTo (move n) (orbit p) (orbit p) := by
  refine MapsTo.closure ?_ (continuous_move _)
  rintro _ ⟨j,rfl⟩
  exact ⟨j+n,(move_add p j n).symm⟩

theorem inside {p q : Space} (a : q ∈ hull p.1 p.2) : q ∈ orbit p := by
  obtain ⟨s,_,t⟩ := Limits.extract a
  exact isClosed_closure.mem_of_tendsto t (Eventually.of_forall fun j => visit p (s j))

theorem formula (p : Space) (F : Space → ℝ) (s n : ℕ) :
    mean p F s n = obs n F (move s p) := by
  simp only [mean,block,obs,avg,sequence,move_add,Nat.add_comm s]

theorem continuous_obs {F : Space → ℝ} (h : Continuous F) (n : ℕ) :
    Continuous (obs n F) := by
  unfold obs avg sequence
  exact continuous_const.mul (continuous_finset_sum _ fun i _ => h.comp (continuous_move i))

theorem next (p : Space) (F : Space → ℝ) (s n : ℕ) :
    mean p (fun q => F (move 1 q)) s n = mean p F (s+1) n := by
  simp only [mean,block,avg,sequence,move_add,Nat.add_assoc]

end SliceOscillations.Weyl.Windows
