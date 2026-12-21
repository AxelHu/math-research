import CutOverlaps.PointSource

/-! A deterministic horizon can prescribe a completely
unrelated finite reading of the coded point at every length.
A nested finite schedule absorbs all these readings with a
square-root delay, in both fixed and moving coordinates. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Information
open Cells Components

variable {A X B : Type*} [MeasurableSpace X]

def joint (f : B → Cells X) (I : Finset B) :=
  (Observation.common_reading f I).choose

theorem joint_reads (f : B → Cells X) (I : Finset B) {i : B} (hi : i ∈ I) :
    (joint f I).refines (f i) := (Observation.common_reading f I).choose_spec i hi

variable [MetricSpace X] [BorelSpace X] [Fintype A] [Nonempty A]
    (f : A → Action X) (Z : ℕ → Cells X)

def targets (i : ℕ) : Cells X :=
  joint (fun w : Word A i =>
    (joint Z (Finset.range (i^2+1))).read ((multiply f i (extend w)).map.continuous.measurable))
    Finset.univ

def advance (P : Cells X) : Cells X :=
  joint (fun a : A => P.read ((f a).map.continuous.measurable)) Finset.univ

def schedule : ℕ → Cells X
  | 0 => targets f Z 0
  | i+1 => (targets f Z (i+1)).pair ((schedule i).pair (advance f (schedule i)))

theorem later_targets (i : ℕ) : (schedule f Z i).refines (targets f Z i) := by
  cases i with
  | zero => exact fun _ => Subset.rfl
  | succ i => rw [schedule]; exact fst _ _

theorem later_schedule (i j : ℕ) (le : i ≤ j) :
    (schedule f Z j).refines (schedule f Z i) := by
  induction j,le using Nat.le_induction with
  | base => exact fun _ => Subset.rfl
  | succ j _ ih =>
    rw [schedule]
    exact ((snd _ _).trans (fst _ _)).trans ih

theorem after_letter (i : ℕ) (a : A) (x y : X)
    (hit : y ∈ (schedule f Z (i+1)).atPoint x) :
    (f a).map y ∈ (schedule f Z i).atPoint ((f a).map x) := by
  rw [schedule] at hit
  exact joint_reads (fun b : A => (schedule f Z i).read ((f b).map.continuous.measurable))
    Finset.univ (Finset.mem_univ a) x hit.2.2

theorem after_word (i n : ℕ) (le : n ≤ i^2) (w : Word A i) (x y : X)
    (hit : y ∈ (schedule f Z i).atPoint x) :
    (multiply f i (extend w)).map y ∈ (Z n).atPoint ((multiply f i (extend w)).map x) := by
  have h := later_targets f Z i x hit
  have word := joint_reads (fun v : Word A i =>
    (joint Z (Finset.range (i^2+1))).read ((multiply f i (extend v)).map.continuous.measurable))
    Finset.univ (Finset.mem_univ w) x h
  exact joint_reads Z (Finset.range (i^2+1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
    ((multiply f i (extend w)).map x) word

end CutOverlaps.Information
