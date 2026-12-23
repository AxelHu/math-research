import CutOverlaps.HistoryTailStop

/-! At the first split the empty space between two candidate letters
survives the common prefix. The lower bound uses the scale of the
completed leaf, uniformly over all depths in the stopping tree. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

namespace Sep

variable (p : Sep D a)

theorem fork (U V W : Piece G) {i j : p.A} (ne : i ≠ j) (x y : unitInterval) :
    tolerance (charge D (U.join ((p.piece i).join V))) ≤
      dist ((U.join ((p.piece i).join V)).act x) ((U.join ((p.piece j).join W)).act y) := by
  have h : charge D U + (p.piece i).cost ≤ charge D (U.join ((p.piece i).join V)) := by
    unfold charge
    linarith only [Piece.cost_lower U ((p.piece i).join V),
      Piece.cost_lower (p.piece i) V,cost_nn V]
  refine (tolerance_anti h).trans ?_
  rw [Grid.tolerance_add]
  exact (mul_le_mul_of_nonneg_left (p.gap _ _ ne (V.act x) (W.act y))
    (tolerance_pos _).le).trans (inverse D U _ _)

theorem walk_gap (n k : ℕ) (U : Piece G) (i j : (p.walk n U k).A) (ne : i ≠ j)
    (x y : unitInterval) : tolerance (charge D (U.join ((p.walk n U k).piece i))) ≤
      dist ((U.join ((p.walk n U k).piece i)).act x)
        ((U.join ((p.walk n U k).piece j)).act y) := by
  induction k generalizing U with
  | zero =>
    revert i j
    simp [walk,Draw.unit]
  | succ k ih =>
    revert i j
    rw [walk]
    by_cases below : (n:ℝ) ≤ U.cost
    · rw [if_pos below]
      simp [Draw.unit]
    rw [if_neg below]
    rintro ⟨i,s⟩ ⟨j,t⟩ ne
    by_cases e : i = j
    · subst j
      have h := ih (U.join (p.piece i)) s t (by intro h; subst t; exact ne rfl)
      simp only [Piece.join_assoc] at h
      exact h
    exact p.fork U ((p.walk n (U.join (p.piece i)) k).piece s)
      ((p.walk n (U.join (p.piece j)) k).piece t) e x y

theorem stop_gap (n : ℕ) (i j : (p.stop n).A) (ne : i ≠ j) (x y : unitInterval) :
    tolerance (n+p.extra+toll D) ≤
      dist (((p.stop n).piece i).act x) (((p.stop n).piece j).act y) := by
  have h := p.walk_gap n n (Piece.empty G) i j ne x y
  simp only [Piece.empty_left] at h
  exact (tolerance_anti (add_le_add_left (p.cost n i).2 _)).trans h

theorem disjoint (n : ℕ) : (p.stop n).separated := by
  intro i j x y eq
  by_contra ne
  have h := p.stop_gap n i j ne x y
  rw [eq,dist_self] at h
  exact (tolerance_pos _).not_ge h

end Sep
end CutOverlaps.History.Tail
