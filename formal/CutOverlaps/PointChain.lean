import CutOverlaps.PointObservation

/-! The chain rule survives the infimum because finite
readings of the point are closed under common refinement. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Observation
open Cells

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (Y : Observation (Path A) X) (p : Process A) {P Q R : Cells (Path A)}

theorem chain (h : P.refines Q) (g : Q.refines R) :
    Y.cost p.law P R = Y.cost p.law Q R + Y.cost p.law P Q := by
  apply le_antisymm
  · by_contra! bad
    let δ := (Y.cost p.law P R - (Y.cost p.law Q R + Y.cost p.law P Q)) / 2
    have hd : 0 < δ := half_pos (sub_pos.mpr bad)
    obtain ⟨F,a⟩ := Y.near_cost p.law Q R hd
    obtain ⟨G,b⟩ := Y.near_cost p.law P Q hd
    have u := Y.cost_le p.law P R (F.pair G)
    rw [Y.combine,nested_cost p h g] at u
    have w := u.trans (add_le_add
      (entropy_mono p.law MeasurableSet.univ Q (under ((Y.read F).fst (Y.read G)) R))
      (entropy_mono p.law MeasurableSet.univ P (under ((Y.read F).snd (Y.read G)) Q)))
    unfold δ at a b
    linarith only [a,b,w]
  · apply Y.le_cost
    intro F
    rw [nested_cost p h g]
    exact add_le_add (Y.cost_le p.law Q R F) (Y.cost_le p.law P Q F)

def alone (P : Cells (Path A)) := Y.cost p.law P (trivialCells A)

theorem decompose (h : P.refines Q) :
    Y.alone p P = Y.alone p Q + Y.cost p.law P Q :=
  Y.chain p h (fun _ _ _ => mem_univ _)

def moved (n : ℕ) : Observation (Path A) X :=
  ⟨Y.value ∘ shift n,Y.measurable.comp (measurable_shift _)⟩

theorem stationary (P : Cells (Path A)) (n : ℕ) :
    (Y.moved n).alone p (P.pull (shift n) (measurable_shift _)) = Y.alone p P := by
  unfold alone cost
  congr 2
  funext F
  exact pull_entropy (shift_preserving p n) P ((trivialCells A).pair (Y.read F))

end CutOverlaps.Observation
