import CutOverlaps.PacketGainTraceSets

/-! Products of an arbitrary row of original pieces and its
prefix and suffix at a specified position. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {d l k m : ℕ} {S : SlotLaw G}

def pack : List (Piece G) → Piece G
  | [] => Piece.empty G
  | a :: l => a.join (pack l)

theorem pack_append (u v : List (Piece G)) :
    pack (u ++ v) = (pack u).join (pack v) := by
  induction u with
  | nil => simp [pack,Piece.empty_left]
  | cons a u ih => rw [List.cons_append,pack,pack,ih,Piece.join_assoc]

theorem pack_last (u : List (Piece G)) (b : Piece G) :
    pack (u ++ [b]) = (pack u).join b := by
  rw [pack_append,pack,pack,Piece.empty_right]

def start (f : Fin d → Piece G) (j : ℕ) := pack ((List.ofFn f).take j)

def rest (f : Fin d → Piece G) (j : ℕ) := pack ((List.ofFn f).drop j)

theorem start_zero (f : Fin d → Piece G) : start f 0 = Piece.empty G := rfl

theorem start_next (f : Fin d → Piece G) (i : Fin d) :
    start f (i.val+1) = (start f i.val).join (f i) := by
  have h : i.val < (List.ofFn f).length := by simp
  unfold start
  rw [List.take_succ_eq_append_getElem h,pack_last,List.getElem_ofFn]

theorem pack_at (f : Fin d → Piece G) (i : ℕ) :
    pack (List.ofFn f) = (start f i).join (rest f i) := by
  rw [start,rest,←pack_append,List.take_append_drop]

theorem start_same {f g : Fin d → Piece G} (i : Fin d) (h : ∀ j < i, f j = g j) :
    start f i.val = start g i.val := by
  apply congrArg pack
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  apply h
  simp only [List.length_take,List.length_ofFn] at h₁
  exact (lt_min_iff.mp h₁).1

theorem rest_same {f g : Fin d → Piece G} (i : Fin d) (h : ∀ j > i, f j = g j) :
    rest f (i.val+1) = rest g (i.val+1) := by
  apply congrArg pack
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  rw [List.getElem_drop,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  apply h
  change i.val < i.val + 1 + j
  omega

theorem packed {K : Set unitInterval} {q : Source K} (r : Original G q) (v : Word q.A d) :
    r.row v = pack (List.ofFn fun i => r.piece (v i)) := by
  induction d with
  | zero => rw [List.ofFn_zero]; rfl
  | succ d ih =>
    rw [r.row_last,ih,List.ofFn_succ' (fun i => r.piece (v i)),List.concat_eq_append,pack_last]

end DistinctPressure.PacketGain.Guarding
