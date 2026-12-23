import CutOverlaps.PlaceSelectMeshLocation

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure.PacketGain

variable (q : Pack A)

def forwardError (V : Cells (Path q.R)) (a : Cells (Path q.R)) (i : ℕ) :=
  entropy q.paths univ V ((CutOverlaps.words q.R i).pair (Grid.moved a i))

def inverseError (W : Cells (Path q.R)) (a : Cells (Path q.R)) (i : ℕ) :=
  entropy q.paths univ (Grid.moved a i) ((CutOverlaps.words q.R i).pair W)

theorem prefix_span (V W : Cells (Path q.R)) {a b : Cells (Path q.R)}
    (ha : Ahead a) (hb : Ahead b) (m : ℕ) :
    rowGain q.ν V m - rowGain q.ν W m ≤ m * (q.singleInfo b - q.singleInfo a) +
      ∑ i ∈ Finset.range m, (q.forwardError V b i + q.inverseError W a i) := by
  induction m with
  | zero => simp only [row_zero,Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty,
      zero_add,sub_zero,le_refl]
  | succ i ih =>
    let U := Grid.moved (CutOverlaps.words q.R 1) i
    let D := CutOverlaps.words q.R i
    have fresh' {t : Cells (Path q.R)} (ht : Ahead t) : cmi q.paths U (Grid.moved t i) D = q.singleInfo t :=
      fresh_info q.ν (ahead_words 1) ht i
    have upper : cmi q.paths U V D ≤ q.singleInfo b + q.forwardError V b i :=
      (exchange q.paths U D V (Grid.moved b i)).trans_eq
        (congrArg (· + q.forwardError V b i) (fresh' hb))
    have lower : q.singleInfo a ≤ cmi q.paths U W D + q.inverseError W a i :=
      (fresh' ha).symm.trans_le (exchange q.paths U D (Grid.moved a i) W)
    rw [row_add,row_add q.ν W,Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,upper,lower]

def later (j l : ℕ) := Grid.moved (CutOverlaps.words q.R l) j

theorem row_test {j l : ℕ} {F V W Z : Cells (Path q.R)} (known : (CutOverlaps.words q.R j).refines F)
    (fine : V.refines W) (tail : Ahead Z) {a b : Cells (Path q.R)}
    (ha : Ahead a) (hb : Ahead b) :
    cmi q.paths (CutOverlaps.words q.R j) ((q.later j l).pair V) F ≤
      (j+l:ℕ) * (q.singleInfo b - q.singleInfo a) +
        (∑ i ∈ Finset.range (j+l), (q.forwardError V b i + q.inverseError W a i)) +
        entropy q.paths univ W ((F.pair (q.later j l)).pair (Grid.moved Z (j+l))) := by
  let T := F.pair (q.later j l)
  let U := CutOverlaps.words q.R (j+l)
  have determines : U.refines T := by
    have both := Chunk.split (A := q.R) j l
    exact ((both.trans (fst _ _)).trans known).pair (both.trans (snd _ _))
  have left : U.refines (CutOverlaps.words q.R j) := (Chunk.split j l).trans (fst _ _)
  have cheap : cmi q.paths (CutOverlaps.words q.R j) (q.later j l) F = 0 :=
    free_after q.paths known (fresh q.ν (ahead_words l) j)
  rw [cmi_chain,cheap,zero_add]
  have weakening := cmi_weaken q.paths (Y := V) ((T.snd U).trans left)
  exact weakening.trans ((subtract_coarse q.paths determines fine (fresh q.ν tail (j+l))).trans
    (add_le_add (q.prefix_span V W ha hb (j+l)) le_rfl))

end Pack

end CutOverlaps.History.Sets
