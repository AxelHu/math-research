module
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Choose.Sum
public import CommutingLifts.CommutingLeavesOrdinary

/-!
# Assigning all occurrences to distinct neighbours of the eliminated vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Reconstruction

variable {V Ω : Type*} (G : SimpleGraph V) (x : V) (col : Ω → V)

/-- The occurrences outside x can repeat, but must cover every other vertex. -/
structure Covers : Prop where
  avoids (o) : col o ≠ x
  onto (v) : v ≠ x → ∃ o, col o = v

abbrev Anchor := {o // G.Adj (col o) x}

variable {G x col}

theorem first_step (hg : G.Connected) {v : V} (h : v ≠ x) :
    ∃ u, G.Adj v u ∧ G.dist u x < G.dist v x := by
  obtain ⟨w,hw⟩ := hg.exists_walk_length_eq_dist v x
  cases w with
  | nil => exact False.elim (h rfl)
  | @cons v u w e p =>
    refine ⟨u,e,?_⟩
    rw [← hw, SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le p)

theorem descend (hg : G.Connected) (hc : Covers x col) (o : Ω) (hn : ¬G.Adj (col o) x) :
    ∃ u, G.Adj (col o) (col u) ∧ G.dist (col u) x < G.dist (col o) x := by
  obtain ⟨v,ha,hv⟩ := first_step hg (hc.avoids o)
  have hm : v ≠ x := by rintro rfl; exact hn ha
  obtain ⟨u,rfl⟩ := hc.onto v hm
  exact ⟨u,ha,hv⟩

def basin (hg : G.Connected) (hc : Covers x col) (o : Ω) : Anchor G x col :=
  if h : G.Adj (col o) x then ⟨o,h⟩ else
    basin hg hc (descend hg hc o h).choose
termination_by G.dist (col o) x
decreasing_by exact (descend hg hc o h).choose_spec.2

theorem basin_at (hg : G.Connected) (hc : Covers x col) (o : Anchor G x col) :
    basin hg hc o.val = o := by
  rw [basin, dite_eq_left o.property]

theorem basin_step (hg : G.Connected) (hc : Covers x col) (o : Ω) (h : ¬G.Adj (col o) x) :
    ∃ u, basin hg hc u = basin hg hc o ∧ G.Adj (col o) (col u) ∧
          G.dist (col u) x < G.dist (col o) x := by
  refine ⟨(descend hg hc o h).choose, ?_, (descend hg hc o h).choose_spec⟩
  conv => rhs; rw [basin, dite_eq_right h]

variable [Fintype Ω]

/-- A rank with smaller values nearer the end of a trace, ties broken by
a fixed order on the occurrences. -/
def orderByDist (G : SimpleGraph V) (x : V) (col : Ω → V) (o : Ω) :=
  G.dist (col o) x * Fintype.card Ω + ((Fintype.equivFin Ω) o).val

lemma orderByDist_lt {i j : Ω} (h : G.dist (col i) x < G.dist (col j) x) :
    orderByDist G x col i < orderByDist G x col j := by
  have h1 := Nat.mul_le_mul_right (Fintype.card Ω) h
  rw [Nat.succ_mul] at h1
  have h2 := ((Fintype.equivFin Ω) i).isLt
  unfold orderByDist
  omega

theorem orderByDist_injective :
    Function.Injective (orderByDist G x col) := by
  intro i j h
  rcases lt_trichotomy (G.dist (col i) x) (G.dist (col j) x) with e|e|e
  · exact ((orderByDist_lt e).ne h).elim
  · unfold orderByDist at h
    rw [e] at h
    exact (Fintype.equivFin Ω).injective (Fin.ext (Nat.add_left_cancel h))
  · exact ((orderByDist_lt e).ne h.symm).elim

end Reconstruction

end CommutingLeaves

end
end CommutingLifts
