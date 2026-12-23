import CutOverlaps.HistoryGateGroup
import CutOverlaps.HistoryStageClasses

/-! Separation with the selector fixed. Revealing also the end records
confines all images to the interval of the first long factor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)


variable (bridge : Bool × Fin J → Piece G)

theorem split_triple (sep : r.separated) (s : Bool × Fin J)
    (z z' : r.A × r.A) (u u' : r.A) (x y : unitInterval)
    (h : (triple r bridge s z u).act x = (triple r bridge s z' u').act y) :
    z = z' ∧ u = u' := by
  obtain ⟨v,w⟩ := z
  obtain ⟨v',w'⟩ := z'
  simp only [triple,Piece.join_act] at h
  obtain rfl := sep v v' _ _ h
  have e := (bridge s).cancel ((r.piece v).cancel h)
  obtain rfl := sep u u' _ _ e
  obtain rfl := sep w w' _ _ ((r.piece u).cancel e)
  exact ⟨rfl,rfl⟩

private theorem recover {A : Type} {s t : Fin (M+1) → A}
    (head : s 0 = t 0) (tail : Fin.tail s = Fin.tail t) : s = t :=
  funext fun i => Fin.cases head (fun j => congrFun tail j) i

theorem disjoint (M : ℕ) (sep : r.separated) :
    Cylinder.DisjointClass (word r bridge M) (idx r M J) := by
  induction M with
  | zero =>
    exact fun _ _ _ _ _ _ => Subsingleton.elim _ _
  | succ M ih =>
    intro u v eq x y h
    change u.1 = v.1 at eq
    rw [word_step,word_step,Piece.join_act,Piece.join_act,eq] at h
    obtain ⟨e,b⟩ := split_triple r bridge sep _ _ _ _ _ _ _ h
    rw [e,b] at h
    have tail := ih (rest r u) (rest r v) (congrArg Fin.tail eq) _ _
      ((triple r bridge _ _ _).cancel h)
    exact Prod.ext eq (Prod.ext
      (recover e (congrArg (fun z => z.2.1) tail))
      (recover b (congrArg (fun z => z.2.2) tail)))

theorem close (M : ℕ) (pos : 0 < M) (large : ∀ i, (n:ℝ) ≤ (r.piece i).cost)
    (u v : Records r M J) (h : v ∈ (seen r M J).atPoint u) (x y : unitInterval) :
    dist ((word r bridge M u).act x) ((word r bridge M v).act y) ≤ period n := by
  cases M with
  | zero => exact (lt_irrefl _ pos).elim
  | succ M =>
    change (v.1,v.2.1) = (u.1,u.2.1) at h
    have e : v.2.1 = u.2.1 := congrArg Prod.snd h
    rw [word_step,word_step,e]
    exact (Tail.span _ _ _).trans (tolerance_anti (large _))

end CutOverlaps.History.Gate
