import CutOverlaps.SharedMaskCost

noncomputable section

/-! Pay for the multiplier list and the mask once.
Each individual terminal cell is charged conditionally
on the known list of linear factors. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary
open Cells

variable {E L K : Type*} [Fintype K] {m : ℕ}

namespace Frames

variable (w : Frames E L K m) (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P] (η : ℝ) (n : ℕ)

def endCost (i : Fin m) :=
  entropy P univ (label (w.terminal p i)) (label (w.marks p))

def count := ∫ x, ((w.expensive p η n x).card:ℝ) ∂P

theorem remembers : (label (w.common p η n)).refines (label (w.marks p)) :=
  fun _ _ eq => (Prod.mk.inj eq).1

theorem common_price {δ : ℝ} (pos : 0 < δ) (small : δ < 1) :
    price P (w.common p η n) ≤ price P (w.marks p) +
      ((n:ℝ)*bits (1-δ) + bits δ*w.count p P η n) := by
  have h : ((label (w.marks p)).pair (label (w.expensive p η n))).refines
      (label (w.common p η n)) := fun _ _ eq => Prod.ext eq.1 eq.2
  exact ((Shared.monotone P h (blank _)).trans (Shared.pair P _ _ _)).trans
    (add_le_add le_rfl (Shared.sparse_price P _ n
      (fun _ => Finset.filter_subset _ _) pos small))

end Frames
namespace View

variable {w : Frames E L K m} (v : View w) (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P] (η : ℝ) (n : ℕ)

theorem one (i : Fin m) :
    price P (v.value p i) ≤ entropy P univ (label (v.value p i)) (w.data p η n i) +
      w.endCost p P i + cmi P (label (v.value p i)) (label (w.common p η n)) (blank _) := by
  let X := label (v.value p i)
  let D := label (w.common p η n)
  let Z := label (w.terminal p i)
  have h := Shared.signal P X D Z
  have e := entropy_mono P MeasurableSet.univ Z (w.remembers p η n)
  rw [price,cmi,pair_unit,Frames.data,Frames.endCost]
  unfold X D Z at h
  unfold Z at e
  linarith only [h,e]

theorem read (i : Fin m) :
    (Shared.index p i).refines (label (v.value p i)) := by
  intro x y h
  have e : y i = x i := h
  change v.value p i y = v.value p i x
  rw [value,value,Rectangle.value,Rectangle.value,e]

theorem retain (law : Predict.marginals p P) (S : Finset (Fin m)) :
    ∑ i ∈ S, price P (v.value p i) ≤
      (∫ x, ∑ i ∈ S, (v.draw p η n P i x).information ∂P) +
      (∑ i ∈ S, w.endCost p P i) +
      (price P (w.common p η n) + (Frames.separate p - price P id)) := by
  rw [v.information p P η n S]
  refine (Finset.sum_le_sum fun i _ => v.one p P η n i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add le_rfl (Shared.selected p P law _ S _ (fun i _ => v.read p i))

end View
end CutOverlaps.Dictionary

/-! Simultaneous finite resolution estimates. The
expensive cardinality refers to the measured variance
test, not to an arbitrary input mask. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law E) (P : Measure (Samples p)) [IsProbabilityMeasure P]

namespace Frames

variable (w : Frames E L K m) (η : ℝ) (n : ℕ)

theorem enlarged (l : ℕ) :
    (∫ x, ((w.marked p η n l x).card:ℝ) ∂P) ≤
      w.count p P η n * ((l + Transfer.width K + 1:ℕ):ℝ) := by
  rw [count,←integral_mul_const]
  refine integral_mono Integrable.of_finite Integrable.of_finite (fun x => ?_)
  simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (w.small p η n l x)

def budget (δ : ℝ) := price P (w.marks p) + ((n:ℝ)*bits (1-δ) + bits δ*w.count p P η n) +
  (separate p - price P id)

end Frames
namespace View

variable {w : Frames E L K m} (v : View w)

theorem resolution (law : Predict.marginals p P)
    {n : ℕ} (room : ∀ x, w.stop (w.marks p x) ≤ n)
    {η δ : ℝ} (hn : 0 ≤ η) (pos : 0 < δ) (small : δ < 1)
    (l : ℕ) (S : Finset (Fin m)) (ready : ∀ i ∈ S, w.ready p i) :
    (∫ x, ((w.marked p η n l x).card:ℝ) ∂P) ≤
      w.count p P η n * ((l + Transfer.width K + 1:ℕ):ℝ) ∧
    (∫ x, ∑ i ∈ S, v.tail p η n P l i x ∂P) ≤
      Board.factor K * Frames.reserve p P K η n l S.card ∧
    (∑ i ∈ S, (price P (v.value p i) - w.endCost p P i)) - w.budget p P η n δ ≤
      ∫ x, ∑ i ∈ S, (v.draw p η n P i x).information ∂P := by
  refine ⟨w.enlarged p P η n l,v.transfer p P law room hn l S ready,?_⟩
  rw [sum_sub_distrib,Frames.budget]
  linarith only [v.retain p P η n law S,w.common_price p P η n pos small]

end View
end CutOverlaps.Dictionary
