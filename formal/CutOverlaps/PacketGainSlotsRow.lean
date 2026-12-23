import CutOverlaps.PacketGainSlotsWord

/-! In an iid row, flatten slots in their original left-to-right
order. The product still has a certificate for these exact slots. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace Original

variable {q : Source K} (r : Original G q)

theorem path_depends {x y : Path q.A} (same : ∀ i : Fin m, x i.val = y i.val) :
    r.path m x = r.path m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [path,ih (fun i => same i.castSucc),show x m = y m from same (Fin.last m)]

theorem row_last (v : Word q.A (m+1)) :
    r.row v = (r.row (fun i : Fin m => v i.castSucc)).join (r.piece (v (Fin.last m))) := by
  have read (i : Fin (m+1)) : MobiusOverlaps.Cuts.extend v i.val = v i := by
    simpa [block] using congrFun (read_extend v) i
  unfold row
  rw [path,show MobiusOverlaps.Cuts.extend v m = v (Fin.last m) from read (Fin.last m)]
  congr 1
  apply r.path_depends
  intro i
  rw [show MobiusOverlaps.Cuts.extend v i.val = v i.castSucc from read i.castSucc]
  simpa [block] using (congrFun (read_extend (fun i : Fin m => v i.castSucc)) i).symm

end Original

namespace SlotLaw

def slice {A : Type} (v : Word A (m*n)) (i : Fin m) : Word A n :=
  fun j => v (finProdFinEquiv (i,j))

theorem first_index (i : Fin m) (j : Fin n) :
    Fin.cast (Nat.succ_mul m n).symm (Fin.castAdd n (finProdFinEquiv (i,j))) =
      finProdFinEquiv (i.castSucc,j) := by
  ext
  simp

theorem last_index (j : Fin n) :
    Fin.cast (Nat.succ_mul m n).symm (Fin.natAdd (m*n) j) =
      finProdFinEquiv (Fin.last m,j) := by
  ext
  simp [Nat.mul_comm,Nat.add_comm]

variable {S : SlotLaw G} {q : Source K} (r : Original G q)

theorem row_placed (f : Fin m → Word S.A n → q.A)
    (ok : ∀ i, S.Placed (fun w => r.piece (f i w))) :
    S.Placed (fun w : Word S.A (m*n) => r.row (fun i => f i (slice w i))) := by
  induction m with
  | zero =>
    have empty : ∀ w : Word S.A (0*n), r.row (fun i => f i (slice w i)) = Piece.empty G :=
      fun _ => rfl
    simp only [empty]
    rw [Nat.zero_mul]
    exact Placed.closed _
  | succ m ih =>
    have left := ih (fun i => f i.castSucc) (fun i => ok i.castSucc)
    have both := Placed.join (Nat.succ_mul m n).symm left (ok (Fin.last m))
    simpa only [Original.row_last,slice,first_index,last_index] using both

end SlotLaw
end DistinctPressure.PacketGain
