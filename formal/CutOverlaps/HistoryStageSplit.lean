import CutOverlaps.HistoryCylinderMarkers

/-! Factor two genuine row words before and after the same site.
The true suffix agrees. Neither prefix nor its length need agree. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

variable (r : Original G q) (i : Fin l) (w v : Word q.A l)

def Split (U A W S : Piece G) : Prop :=
  U.length = A.length + W.length + S.length ∧
  ∀ z : unitInterval, U.act z = A.act (W.act (S.act z))

theorem Split.add {U A W S : Piece G} (e : Split U A W S) (Z : Piece G) :
    Split (U.join Z) A W (S.join Z) := by
  refine ⟨?_,fun z => e.2 _⟩
  change U.length + Z.length = A.length + W.length + (S.length + Z.length)
  rw [e.1,Nat.add_assoc]

private theorem extend_read {A : Type} [Nonempty A] (w : Word A l) (j : Fin l) :
    MobiusOverlaps.Cuts.extend w j.val = w j := by
  simpa [block] using congrFun (read_extend w) j

private theorem split_head (r : Original G q) (i : Fin l) (w : Word q.A l) :
    Split (r.path (i.val+1) (MobiusOverlaps.Cuts.extend w))
      (r.path i.val (MobiusOverlaps.Cuts.extend w)) (r.piece (w i)) (Piece.empty G) := by
  rw [Original.path,extend_read]
  exact ⟨rfl,fun _ => rfl⟩

theorem split (ht : Clock.tail i v = Clock.tail i w) :
    ∃ A A' S : Piece G, Split (r.row w) A (r.piece (w i)) S ∧
      Split (r.row v) A' (r.piece (v i)) S := by
  suffices h : ∀ n ≥ i.val+1, n ≤ l → ∃ S : Piece G,
      Split (r.path n (MobiusOverlaps.Cuts.extend w))
        (r.path i.val (MobiusOverlaps.Cuts.extend w)) (r.piece (w i)) S ∧
      Split (r.path n (MobiusOverlaps.Cuts.extend v))
        (r.path i.val (MobiusOverlaps.Cuts.extend v)) (r.piece (v i)) S from
    ⟨_,_,h l i.isLt le_rfl⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact fun _ => ⟨_,split_head r i w,split_head r i v⟩
  | succ n bn ih =>
    intro hn
    obtain ⟨S,u,t⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin l := ⟨n,hn⟩
    have eq : v j = w j := congrFun ht ⟨j,bn⟩
    rw [Original.path,Original.path,extend_read w j,extend_read v j,eq]
    exact ⟨_,u.add _,t.add _⟩

end CutOverlaps.History.Cylinder
