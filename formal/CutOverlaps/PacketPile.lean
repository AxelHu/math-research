import CutOverlaps.PacketProcessing

/-! Keep a separate arbitrary translation for each group. Exchange
of its coordinates leaves all the other groups fixed. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {E K : Type*} [Fintype K] {m r : ℕ} (p : Fin m → Law E)
  (Y : Fin m → E → Space K) (group : Fin m → Fin r) (t : ℕ) (z : Fin r → Space K)

def members (group : Fin m → Fin r) (j : Fin r) :=
  univ.filter fun i => group i = j

def piece (j : Fin r) (x : Samples p) :=
  z j + (2:ℝ)^t • (∑ i ∈ members group j, Y i ((p i).value (x i)))

def pile (S : Finset (Fin r)) (x : Samples p) := ∑ j ∈ S, piece p Y group t z j x

theorem pile_all (x : Samples p) :
    pile p Y group t z univ x = (∑ j, z j) + (2:ℝ)^t • old p Y x := by
  have maps (i : Fin m) (_ : i ∈ univ) : group i ∈ univ := mem_univ _
  rw [pile]
  simp only [piece,sum_add_distrib,←smul_sum]
  exact congrArg ((∑ j, z j) + ·) (congrArg ((2:ℝ)^t • ·)
    (sum_fiberwise_of_maps_to maps (fun i => Y i ((p i).value (x i)))))

theorem piece_cross (j : Fin r) (x y : Samples p) :
    piece p Y group t z j (cross p (members group j) x y) =
      piece p Y group t z j x := by
  rw [piece,piece]
  congr 2
  exact sum_congr rfl fun i hi => by rw [cross,if_pos hi]

theorem pile_cross {S : Finset (Fin r)} {j : Fin r} (hj : j ∉ S) (x y : Samples p) :
    pile p Y group t z S (cross p (members group j) y x) =
      pile p Y group t z S x := by
  refine sum_congr rfl fun l hl => ?_
  rw [piece,piece]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have e : i ∉ members group j := by
    intro h
    have eq := ((mem_filter.mp hi).2).symm.trans (mem_filter.mp h).2
    exact hj (eq ▸ hl)
  rw [cross,if_neg e]

end CutOverlaps.Dictionary.Packet
