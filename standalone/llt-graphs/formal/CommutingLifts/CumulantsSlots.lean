module
public import CommutingLifts.CumulantsGrid

/-!
# Separated inversions and their neighboring slots on a skew tuple
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

def On (p : Pairs C) (u : V) := g.col u = p.val.1 ∨ g.col u = p.val.2

/-- The two-column restriction, before deleting any edge. -/
def Step (p : Pairs C) (u v : V) :=
  g.Attack u v ∧ g.On p u ∧ g.On p v

def pos (p : Pairs C) (u : V) : ℤ :=
  2 * g.ct u + if g.col u = p.val.1 then 0 else 1

theorem pos_left {p : Pairs C} {u : V} (h : g.col u = p.val.1) :
    g.pos p u = 2 * g.ct u := by simp [pos, h]

theorem pos_right {p : Pairs C} {u : V} (h : g.col u = p.val.2) :
    g.pos p u = 2 * g.ct u + 1 := by simp [pos, h, p.property.ne']

theorem inject {p : Pairs C} {u v : V} (hu : g.On p u) (hv : g.On p v)
    (h : g.pos p u = g.pos p v) : u = v := by
  rcases hu with ha|ha <;> rcases hv with hb|hb
  · rw [g.pos_left ha, g.pos_left hb] at h
    exact g.unique (ha.trans hb.symm) (by omega)
  · rw [g.pos_left ha, g.pos_right hb] at h
    omega
  · rw [g.pos_right ha, g.pos_left hb] at h
    omega
  · rw [g.pos_right ha, g.pos_right hb] at h
    exact g.unique (ha.trans hb.symm) (by omega)

theorem options {p : Pairs C} {u v : V} (h : g.Step p u v) :
    (g.col u = p.val.1 ∧ g.col v = p.val.2 ∧ g.ct u = g.ct v) ∨
    (g.col u = p.val.2 ∧ g.col v = p.val.1 ∧ g.ct v = g.ct u + 1) := by
  have := p.property
  unfold Step Attack On at h
  grind

theorem next {p : Pairs C} {u v : V} (h : g.Step p u v) :
    g.pos p v = g.pos p u + 1 := by
  rcases g.options h with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw [g.pos_left a, g.pos_right b, c]
  · rw [g.pos_right a, g.pos_left b, c]
    omega

theorem step_of_pos {p : Pairs C} {u v : V} (hu : g.On p u) (hv : g.On p v)
    (h : g.pos p v = g.pos p u + 1) : g.Step p u v := by
  refine ⟨?_,hu,hv⟩
  rcases hu with ha|ha <;> rcases hv with hb|hb
  · rw [g.pos_left ha, g.pos_left hb] at h
    omega
  · rw [g.pos_left ha, g.pos_right hb] at h
    exact Or.inl ⟨by rw [ha,hb]; exact p.property, by omega⟩
  · rw [g.pos_right ha, g.pos_left hb] at h
    exact Or.inr ⟨by rw [ha,hb]; exact p.property, by omega⟩
  · rw [g.pos_right ha, g.pos_right hb] at h
    omega

theorem two {p : Pairs C} {u v a : V} (h : g.Step p u v) (k : g.Step p v a) :
    g.Vert u a := by
  have := p.property
  have he : g.col u = g.col a ∧ g.ct a = g.ct u + 1 := by
    have := g.options h
    have := g.options k
    grind
  refine ⟨he.1,?_⟩
  unfold ct at he
  rw [he.1] at he
  omega

theorem dec {u v : V} (h : g.Vert u v) : g.level u = g.level v + 1 := by
  have := g.low v
  unfold level
  rw [h.1,h.2]
  omega

theorem pos_below (p : Pairs C) {u v : V} (h : g.Vert u v) :
    g.pos p v = g.pos p u + 2 := by
  unfold pos ct
  rw [h.1,h.2]
  omega

theorem follow {p : Pairs C} {u v : V} (h : g.Step p u v)
    (hi : g.level v < g.level u) :
    ∃ a, g.Step p v a := by
  obtain ⟨a,ha⟩ := g.down (u := u) (by omega)
  have h₀ := g.pos_below p ha
  have h₁ := g.next h
  have hon : g.On p a := by unfold On; rw [← ha.1]; exact h.2.1
  exact ⟨a, g.step_of_pos h.2.2 hon (by omega)⟩

theorem precede {p : Pairs C} {u v : V} (h : g.Step p u v)
    (hi : g.level v < g.level u) (hd : g.tag u = g.tag v) :
    ∃ a, g.Step p a u := by
  have hc := (g.internal g.canonical hd h.1).mp hi
  have hb := g.bounds _ _ hc hd
  have he : g.ct u = g.ct v := h.1.resolve_right (fun e => lt_asymm e.1 hc) |>.2
  unfold ct at he
  have := g.low v
  have := g.high u
  obtain ⟨a,hcol,hr⟩ := g.full (g.col v) (g.row v+1) (by omega) (by omega)
  have h₀ := g.pos_below p (show g.Vert a v from ⟨hcol,hr⟩)
  have h₁ := g.next h
  have hon : g.On p a := by unfold On; rw [hcol]; exact h.2.2
  exact ⟨a, g.step_of_pos hon h.2.1 (by omega)⟩

variable {L : Type*} [LinearOrder L]

abbrev Hits (p : Pairs C) (w : V → L) :=
  {e : V × V // g.Step p e.1 e.2 ∧ w e.2 < w e.1}

abbrev Mark (p : Pairs C) := g.Hits p g.level

theorem spacing {p : Pairs C} (i j : g.Mark p)
    (hle : g.pos p i.val.1 < g.pos p j.val.1) :
    g.pos p i.val.1 + 2 ≤ g.pos p j.val.1 := by
  obtain ⟨hi,hi'⟩ := i.property
  obtain ⟨hj,hj'⟩ := j.property
  by_contra hn
  have := g.next hi
  have he := g.inject hi.2.2 hj.2.1 (by omega)
  rw [he] at hi hi'
  have := g.dec (g.two hi hj)
  omega

theorem marks_eq {p : Pairs C} (i j : g.Mark p)
    (he : g.pos p i.val.1 = g.pos p j.val.1) : i = j := by
  have hi := i.property.1
  have hj := j.property.1
  exact Subtype.ext (Prod.ext (g.inject hi.2.1 hj.2.1 he)
    (g.inject hi.2.2 hj.2.2 (by rw [g.next hi,g.next hj,he])))

end Grid

end Cumulants

end
end CommutingLifts
