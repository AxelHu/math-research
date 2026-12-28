module
public import CommutingLifts.CumulantsCoordinates
public import CommutingLifts.CumulantsColors

/-!
# French skew tuples and the direction of internal inversions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

/-- A skew tuple in French coordinates. Columns are nonempty intervals,
ordered by diagram and then right to left. Empty columns can be suppressed.
All order and boundary axioms concern only the underlying boxes. -/
structure Grid (V C T : Type*) [LinearOrder V] [LinearOrder C] [LinearOrder T] where
  col : V → C
  row : V → ℤ
  diag : C → T
  x : C → ℤ
  lo : C → ℤ
  hi : C → ℤ
  sorted : Monotone diag
  bounds : ∀ a b, a < b → diag a = diag b → x b < x a ∧ lo a ≤ lo b ∧ hi a ≤ hi b
  low : ∀ u, lo (col u) ≤ row u
  high : ∀ u, row u ≤ hi (col u)
  full : ∀ a y, lo a ≤ y → y ≤ hi a → ∃ v, col v = a ∧ row v = y
  between : ∀ a b, a < b → diag a = diag b → lo b ≤ hi a → x b + 1 < x a →
    ∃ c, a < c ∧ c < b ∧ x c = x b + 1
  order : ∀ u v, u < v ↔
    x (col u) - row u < x (col v) - row v ∨
    x (col u) - row u = x (col v) - row v ∧ col u < col v
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

def ct (u : V) := g.x (g.col u) - g.row u
def level (u : V) := (g.row u - g.lo (g.col u)).toNat
def tag (u : V) := g.diag (g.col u)

def Attack (u v : V) : Prop :=
  (g.col u < g.col v ∧ g.ct u = g.ct v) ∨
  (g.col v < g.col u ∧ g.ct v = g.ct u + 1)

def Vert (u v : V) : Prop :=
  g.col u = g.col v ∧ g.row u = g.row v + 1

def Horiz (u v : V) : Prop :=
  g.tag u = g.tag v ∧ g.x (g.col v) = g.x (g.col u) + 1 ∧ g.row u = g.row v

variable {L : Type*} [LinearOrder L]

structure Valid (w : V → L) : Prop where
  vert : ∀ u v, g.Vert u v → w v < w u
  horiz : ∀ u v, g.Horiz u v → w u ≤ w v

theorem canonical : g.Valid g.level := by
  constructor
  · intro u v h
    have h₀ := g.low v
    obtain ⟨he,hy⟩ := h
    unfold level
    rw [he]
    omega
  · rintro u v ⟨ht,hx,hy⟩
    have hc : g.col v < g.col u := by
      rcases lt_trichotomy (g.col v) (g.col u) with h|h|h
      · exact h
      · rw [h] at hx
        omega
      · have := (g.bounds _ _ h ht).1
        omega
    have := (g.bounds _ _ hc ht.symm).2.1
    unfold level
    omega

theorem unique {u v : V} (hc : g.col u = g.col v) (he : g.ct u = g.ct v) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exfalso
    have hv : g.ct u < g.ct v ∨ g.ct u = g.ct v ∧ g.col u < g.col v := (g.order _ _).mp h
    simp [he,hc] at hv
  · exact h
  · exfalso
    have hv : g.ct v < g.ct u ∨ g.ct v = g.ct u ∧ g.col v < g.col u := (g.order _ _).mp h
    simp [he,hc] at hv

theorem earlier {u v : V} (h : g.Attack u v) : u < v := by
  rw [g.order]
  change g.ct u < g.ct v ∨ g.ct u = g.ct v ∧ _
  rcases h with ⟨a,b⟩|⟨_,e⟩
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl (by omega)

theorem forward {u v : V} (h : g.Vert u v) : u < v := by
  rw [g.order, h.1, h.2]
  exact Or.inl (by omega)

theorem leftward {u v : V} (ht : g.tag u = g.tag v)
    (h : g.x (g.col u) < g.x (g.col v)) : g.col v < g.col u := by
  rcases lt_trichotomy (g.col v) (g.col u) with hc|hc|hc
  · exact hc
  · rw [hc] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm (g.bounds _ _ hc ht).1 h).elim

theorem horizontal {u v : V} (h : g.Horiz u v) : g.Attack u v :=
  Or.inr ⟨g.leftward h.1 (by rw [h.2.1]; omega), by
    unfold ct
    rw [h.2.1, h.2.2]
    omega⟩

theorem down {u : V} (h : 0 < g.level u) : ∃ v, g.Vert u v := by
  have := g.high u
  unfold level at h
  obtain ⟨v,hc,he⟩ := g.full (g.col u) (g.row u - 1) (by omega) (by omega)
  exact ⟨v,hc.symm,by omega⟩

theorem climb {w : V → L} (hw : g.Valid w) {u v : V}
    (hc : g.col u = g.col v) (hy : g.row u < g.row v) : w u < w v := by
  have h₀ := g.low u
  rw [hc] at h₀
  obtain ⟨b,hb⟩ := g.down (u := v) (by unfold level; omega)
  have hb' := hw.vert _ _ hb
  have e := hb.2
  have ha := hc.trans hb.1
  rcases lt_or_eq_of_le (show g.row u ≤ g.row b by omega) with h|h
  · exact lt_trans (climb hw ha h) hb'
  · rwa [g.unique ha (by unfold ct; rw [ha,h])]
termination_by (g.row v - g.row u).toNat
decreasing_by omega

theorem across {w : V → L} (hw : g.Valid w) {u v : V}
    (hd : g.tag v = g.tag u) (hc : g.col v < g.col u)
    (hy : g.row u = g.row v) : w u ≤ w v := by
  have h₀ := g.low u
  have h₁ := g.high v
  have h₂ := (g.bounds _ _ hc hd).1
  by_cases hx : g.x (g.col v) = g.x (g.col u) + 1
  · exact hw.horiz u v ⟨hd.symm,hx,hy⟩
  obtain ⟨c,hvc,hcu,he⟩ := g.between _ _ hc hd (by omega) (by omega)
  have hdc : g.diag c = g.diag (g.col u) :=
    le_antisymm (g.sorted hcu.le) (le_trans (le_of_eq hd.symm) (g.sorted hvc.le))
  have hlo := (g.bounds _ _ hcu hdc).2.1
  have htc : g.diag (g.col v) = g.diag c := Eq.trans hd hdc.symm
  have hhi := (g.bounds _ _ hvc htc).2.2
  obtain ⟨b,hb,hr⟩ := g.full c (g.row u) (by omega) (by omega)
  exact (hw.horiz u b ⟨by unfold tag; rw [hb,hdc], by rw [hb,he], hr.symm⟩).trans
    (across hw (u := b) (v := v) (by unfold tag; rw [hb,htc])
      (by rw [hb]; exact hvc) (hr.trans hy))
termination_by (g.x (g.col v) - g.x (g.col u)).toNat
decreasing_by rw [hb,he]; omega

theorem northeast {w : V → L} (hw : g.Valid w) {u v : V}
    (hd : g.tag v = g.tag u) (hc : g.col v < g.col u)
    (hy : g.row u < g.row v) : w u < w v := by
  have hlo := (g.bounds _ _ hc hd).2.1
  have := g.low u
  have := g.high v
  obtain ⟨b,hb,hr⟩ := g.full (g.col v) (g.row u) (by omega) (by omega)
  exact lt_of_le_of_lt
    (g.across hw (v := b) (by unfold tag; rw [hb]; exact hd) (by rwa [hb]) hr.symm)
    (g.climb hw hb (by omega))

theorem internal {w : V → L} (hw : g.Valid w) {u v : V}
    (hd : g.tag u = g.tag v) (h : g.Attack u v) :
    w v < w u ↔ g.col u < g.col v := by
  rcases h with ⟨hc,he⟩ | ⟨hc,he⟩
  · have := (g.bounds _ _ hc hd).1
    unfold ct at he
    exact iff_of_true (g.northeast hw hd hc (by omega)) hc
  · have := (g.bounds _ _ hc hd.symm).1
    unfold ct at he
    have hle : w u ≤ w v := by
      rcases lt_or_eq_of_le (show g.row u ≤ g.row v by omega) with h|h
      · exact (g.northeast hw hd.symm hc h).le
      · exact g.across hw hd.symm hc h
    exact iff_of_false (not_lt.mpr hle) (not_lt.mpr hc.le)

end Grid

end Cumulants

end
end CommutingLifts
