module
public import CommutingLifts.CumulantsOriginal

/-!
# Vertical strips in the second diagram of an aligned pair
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}

/-- The geometric hypotheses actually needed at a row end. All columns
start at the same height. An upper or equal row of either diagram
ends weakly to the left of a marked box. -/
structure Strip (g : Grid V C T) (p : Pairs T) (S : Finset V) : Prop where
  common : ∀ a b, g.lo a = g.lo b
  second : ∀ v ∈ S, g.tag v = p.val.2
  finalBox : ∀ v ∈ S, ∀ u, g.row v ≤ g.row u → g.x (g.col u) ≤ g.x (g.col v)
  upper : ∀ v ∈ S, ∀ u, g.col u = g.col v → g.row v < g.row u → u ∈ S

/-- New letters form a final segment of the alphabet and are assigned
in decreasing order in the column-offset reading order. -/
structure Largest (S : Finset V) (w : V → L) : Prop where
  big : ∀ v ∈ S, ∀ u, u ∉ S → w u < w v
  desc : ∀ u ∈ S, ∀ v ∈ S, u < v → w v < w u

/-- The tableau on precisely the boxes left after the removal. -/
structure Remaining (g : Grid V C T) (S : Finset V) (w : V → L) : Prop where
  vert : ∀ u v, g.Vert u v → u ∉ S → v ∉ S → w v < w u
  horiz : ∀ u v, g.Horiz u v → u ∉ S → v ∉ S → w u ≤ w v

namespace Strip
variable (h : Strip g p S) {w : V → L} {u v : V}
include h

theorem earlier (_hu : u ∈ S) (hv : v ∈ S) (hy : g.row v < g.row u) : u < v :=
  (g.order u v).mpr (.inl (by have := h.finalBox v hv u hy.le; omega))

theorem unique (hu : u ∈ S) (hv : v ∈ S) (hy : g.row u = g.row v) : u = v := by
  have hx := le_antisymm (h.finalBox v hv u hy.ge) (h.finalBox u hu v hy.le)
  have ht : g.tag u = g.tag v := (h.second u hu).trans (h.second v hv).symm
  have hc : g.col u = g.col v := by
    rcases lt_trichotomy (g.col u) (g.col v) with a|a|a
    · exact ((g.bounds _ _ a ht).1.ne hx.symm).elim
    · exact a
    · exact ((g.bounds _ _ a ht.symm).1.ne hx).elim
  exact g.unique hc (by simp only [Grid.ct, hx, hy])

theorem valid (hw : Largest S w) (hv : Remaining g S w) : g.Valid w := by
  constructor
  · intro a b e
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · exact hw.desc a ha b hb (g.forward e)
      · exact hw.big a ha b hb
    exact hv.vert a b e ha fun hb =>
      ha (h.upper b hb a e.1 (by rw [e.2]; omega))
  · intro a b e
    have ha : a ∉ S := fun ha => by
      have := h.finalBox a ha b e.2.2.le
      rw [e.2.1] at this
      omega
    by_cases hb : b ∈ S
    · exact (hw.big b hb a ha).le
    exact hv.horiz a b e ha hb

theorem old {v : V} (ht : g.tag v = p.val.1) : v ∉ S :=
  fun hv => p.property.ne (ht.symm.trans (h.second v hv))

theorem agrees (hw : Largest S w) (ha : g.original p u v)
    (hs : u ∈ S ∨ v ∈ S) : w v < w u ↔ g.level v < g.level u := by
  rcases ha with ⟨a,_,c⟩|⟨a,_,c⟩
  · have hu := h.old a
    have hv := hs.resolve_left hu
    have hy : g.row u ≤ g.row v := by
      by_contra! hn
      have := h.finalBox v hv u hn.le
      unfold Grid.ct at c
      omega
    apply iff_of_false (hw.big v hv u hu).not_gt
    unfold Grid.level
    rw [h.common (g.col v) (g.col u)]
    omega
  · have hv := h.old a
    have hu := hs.resolve_right hv
    have hy : g.row v < g.row u := by
      by_contra! hn
      have := h.finalBox u hu v hn
      unfold Grid.ct at c
      omega
    apply iff_of_true (hw.big u hu v hv)
    unfold Grid.level
    have := g.low v
    rw [h.common (g.col u) (g.col v)]
    omega

end Strip

end BalancedFusion

end
end CommutingLifts
