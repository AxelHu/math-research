import CutOverlaps.PlaceSelectCollisionFinal
import CutOverlaps.PacketGainRowGrid
import CutOverlaps.HistorySourcePoint

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

structure Pack (A : Type*) where
  R : Type
  [space : MeasurableSpace R]
  [atoms : MeasurableSingletonClass R]
  [finite : Fintype R]
  [live : Nonempty R]
  ν : Measure R
  [prob : IsProbabilityMeasure ν]
  word : R → List A
  positive : ∀ j, 0 < (word j).length

attribute [instance] Pack.space Pack.atoms Pack.finite Pack.live Pack.prob

namespace Pack

variable (q : Pack A)

def map (φ : A → ℂ → ℂ) (j : q.R) := RealMultipliers.word φ (q.word j)

def row (w : Word q.R k) := (List.ofFn (fun i => q.word (w i))).flatten

abbrev paths := Line.independent q.ν

def point (φ : A → ℂ → ℂ) := History.codingPoint (q.map φ) 0

theorem word_row (w : Word q.R k) : RealMultipliers.word φ (q.row w) =
    RealMultipliers.word (q.map φ) (List.ofFn w) := by
  induction k with
  | zero => simp [row, RealMultipliers.word]
  | succ k ih =>
    simp only [row, List.ofFn_succ, List.flatten_cons, RealMultipliers.word_append]
    exact congrArg (fun g => (q.map φ (w 0)) ∘ g) (ih (fun j => w j.succ))

theorem row_path (w : Path q.R) : RealMultipliers.word φ (q.row (block 0 k w)) =
     composeMaps (q.map φ) k w := by
  rw [word_row, History.composed_word]

theorem length (short : ∀ j, (q.word j).length ≤ m) (w : Word q.R k) :
    (q.row w).length ≤ m*k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    simp only [row, List.ofFn_succ, List.flatten_cons, List.length_append, Nat.mul_succ]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih _) (short _)

end Pack

end CutOverlaps.History.Sets
