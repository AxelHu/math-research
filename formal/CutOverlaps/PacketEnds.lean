import CutOverlaps.PacketRefresh

/-! The shift in the one-copy estimate is free. Use it to cancel the
current anchor exactly. The terminal price is the unshifted physical
reading of the actual partial sum through the current coordinate. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {E K : Type*} [Fintype K] {m : ℕ} (p : Fin m → Law E)
    (Y : Fin m → E → Space K) (S : Finset (Fin m)) (j : Fin m)

def readCurrent (t : ℕ) (v : Space K) (a : Fin (p j).size) :=
  (2:ℝ)^t • Y j ((p j).value a) - v

def partialSum (x : Samples p) := ∑ i ∈ S, Y i ((p i).value (x i))

theorem masked_sum (x : Samples p) :
    old p (useOld Y S) x = partialSum p Y S x := by
  simp only [old,useOld,ite_apply]
  rw [←sum_filter]
  simp [partialSum]

theorem without_current (hj : j ∉ S) (x : Samples p) (a : Fin (p j).size) :
    partialSum p Y (insert j S) (Function.update x j a) =
      Y j ((p j).value a) + old p (useOld Y S) x := by
  rw [partialSum,sum_insert hj,Function.update_self,masked_sum,partialSum]
  congr 1
  exact sum_congr rfl fun i hi => by
    have e : i ≠ j := by rintro rfl; contradiction
    rw [Function.update_of_ne e]

theorem joint_value (hj : j ∉ S) (t : ℕ) (v : Space K)
    (z : Fin (p j).size × Samples p) :
    v + combined (readCurrent p Y j t v) p (useOld Y S) t z =
      (2:ℝ)^t • partialSum p Y (insert j S) (Function.update z.2 j z.1) := by
  rw [combined,readCurrent,without_current p Y S j hj,smul_add]
  abel

theorem joint_price (hj : j ∉ S) (t n : ℕ) (v : Space K) :
    onePrice (p j).mass (readCurrent p Y j t v) p (useOld Y S) t n v =
      H (Narrow.copies p) (t+n) (partialSum p Y (insert j S)) := by
  have a := read_entropy (updated p j).measurable (joint p j)
    (label (fun x => (Natural.grid K).cell n
      ((2:ℝ)^t • partialSum p Y (insert j S) x))) (blank _)
  rw [(updated p j).map_eq] at a
  rw [onePrice,rescale]
  simp_rw [joint_value p Y S j hj]
  exact a

end CutOverlaps.Dictionary.Packet
