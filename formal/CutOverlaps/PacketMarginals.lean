import CutOverlaps.PacketPile

/-! The marginal gain of each translated group is controlled by its
one-group entropy gain plus three bits per ambient coordinate. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {E K F : Type*} [Fintype K] {m r : ℕ}
  [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
  (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
  (p : Fin m → Law E) (Y : Fin m → E → Space K)
  (group : Fin m → Fin r) (t : ℕ) (z : Fin r → Space K)

def addPiece (j : Fin r) (x : F × Samples p) := piece p Y group t z j x.2 + X x.1

def addPile (S : Finset (Fin r)) (x : F × Samples p) := pile p Y group t z S x.2 + X x.1

theorem pile_free (n : ℕ) {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S) :
    Separate (P.prod (Narrow.copies p))
      ((observation n (addPiece X p Y group t z j)).pair
        (label (fun x => piece p Y group t z j x.2)))
      (label (fun x => pile p Y group t z S x.2)) := by
  apply exchange_independence _ (splitPair p (members group j))
    (split_probability P p (members group j))
  · intro x y
    apply Cells.stable
    have eq := piece_cross p Y group t z j x.2 y.2
    refine ⟨?_,eq⟩
    change mesh (2^n) (piece p Y group t z j (cross p (members group j) x.2 y.2) + X x.1) =
      mesh (2^n) (piece p Y group t z j x.2 + X x.1)
    rw [eq]
  intro x y
  apply Cells.stable
  exact pile_cross p Y group t z hj x.2 y.2

def bill (n : ℕ) (j : Fin r) :=
  H (P.prod (Narrow.copies p)) n (addPiece X p Y group t z j) - H P n X +
    3*Fintype.card K

theorem add_one (n : ℕ) {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S) :
    H (P.prod (Narrow.copies p)) n (addPile X p Y group t z (insert j S)) -
    H (P.prod (Narrow.copies p)) n (addPile X p Y group t z S) ≤ bill P X p Y group t z n j := by
  have e : addPile X p Y group t z (insert j S) =
      fun x => piece p Y group t z j x.2 + (pile p Y group t z S x.2 + X x.1) := by
    funext x
    rw [addPile,pile,sum_insert hj,add_assoc]
    rfl
  have a : H (P.prod (Narrow.copies p)) n (fun x => X x.1) = H P n X :=
    fst_price P _ (fun x => (Natural.grid K).cell n (X x))
  rw [e,bill,←a]
  unfold addPile addPiece
  exact diminishing (P.prod (Narrow.copies p)) n (fun x => X x.1) (fun x => pile p Y group t z S x.2)
    (fun x => piece p Y group t z j x.2) (first_free P _ X (piece p Y group t z j) n)
    (pile_free P X p Y group t z n hj)

theorem pile_budget (n : ℕ) (S : Finset (Fin r)) :
    H (P.prod (Narrow.copies p)) n (addPile X p Y group t z S) - H P n X ≤
      ∑ j ∈ S, bill P X p Y group t z n j := by
  induction S using Finset.induction_on with
  | empty =>
    have e : addPile X p Y group t z ∅ = fun x => X x.1 := by
      funext x
      simp [addPile,pile]
    have a : H (P.prod (Narrow.copies p)) n (fun x => X x.1) = H P n X :=
      fst_price P _ (fun x => (Natural.grid K).cell n (X x))
    rw [e,a,sub_self,sum_empty]
  | @insert j S hj ih =>
    rw [sum_insert hj]
    linarith only [ih,add_one P X p Y group t z n hj]

end CutOverlaps.Dictionary.Packet
