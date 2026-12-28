module
public import CommutingLifts.CumulantsNormalize

/-!
# All three interval graphs required for the word filtration
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock

/-- The local interval property. Only triples containing two edges
are needed. In particular other components may be interleaved. -/
structure Interval {V : Type*} [LinearOrder V] (E : V → V → Prop) : Prop where
  forward : ∀ {i j}, E i j → i < j
  close : ∀ {i j k}, i < j → j < k → E i k → E i j ∨ E j k → E i j ∧ E j k

end Stock
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

def Unit (u v : V) :=
  g.ct v ≤ g.ct u ∨ g.ct v = g.ct u + 1 ∧ g.col v ≤ g.col u

theorem cmp {u v : V} (h : u < v) :
    g.ct u < g.ct v ∨ g.ct u = g.ct v ∧ g.col u < g.col v := (g.order u v).mp h

theorem short {u v : V} (h : g.Attack u v) : g.Unit u v := by
  rcases h with ⟨_,he⟩|⟨hl,he⟩
  · exact .inl he.ge
  · exact .inr ⟨he,hl.le⟩

theorem between_edges {u v w : V} (h : u < v) (k : v < w) (hl : g.Unit u w) :
    g.Attack u v ∧ g.Attack v w := by
  have := g.cmp h
  have := g.cmp k
  unfold Unit at hl
  unfold Attack
  grind

theorem triangle {u v w : V} {B : Setoid T} (h : u < v) (k : v < w)
    (hl : g.Unit u w) (hb : B (g.tag u) (g.tag w))
    (ht : B (g.tag u) (g.tag v) ∨ B (g.tag v) (g.tag w)) :
    g.graph B u v ∧ g.graph B v w := by
  obtain ⟨h₁,h₂⟩ := g.between_edges h k hl
  rcases ht with a|b
  · exact ⟨⟨h₁,a⟩,h₂,B.trans (B.symm a) hb⟩
  · exact ⟨⟨h₁,B.trans hb (B.symm b)⟩,h₂,b⟩

theorem ordinary (B : Setoid T) : Stock.Interval (g.graph B) where
  forward h := g.earlier h.1
  close h k hl ht :=
    g.triangle h k (g.short hl.1) hl.2 (ht.imp And.right And.right)

theorem vertical_more (B : Setoid T) {a b : V} (h : g.Vert a b) :
    Stock.Interval (fun u v => g.graph B u v ∨ u = a ∧ v = b) := by
  have hl : g.Unit a b := by
    right
    exact ⟨by unfold ct; rw [h.1,h.2]; omega,h.1.ge⟩
  have ht : B (g.tag a) (g.tag b) := by unfold tag; rw [h.1]
  have aux {u v : V} (hu : g.graph B u v ∨ u = a ∧ v = b) :
      u < v ∧ g.Unit u v ∧ B (g.tag u) (g.tag v) := by
    rcases hu with hu|⟨rfl,rfl⟩
    · exact ⟨g.earlier hu.1,g.short hu.1,hu.2⟩
    · exact ⟨g.forward h,hl,ht⟩
  constructor
  · intro u v h'
    exact (aux h').1
  intro u v w h₁ h₂ he hk
  have hs := (aux he).2
  have hm := hk.imp (fun e => (aux e).2.2) (fun e => (aux e).2.2)
  obtain ⟨hu,hv⟩ := g.triangle h₁ h₂ hs.1 hs.2 hm
  exact ⟨.inl hu,.inl hv⟩

theorem consecutive {a b : V} (h : g.Horiz a b) (c : C)
    (h₁ : g.col b < c) (h₂ : c < g.col a) : False := by
  have hd : g.diag (g.col a) = g.diag (g.col b) := h.1
  have hc := le_antisymm (g.sorted h₂.le) (hd.le.trans (g.sorted h₁.le))
  have hx := (g.bounds _ _ h₂ hc).1
  have hy := (g.bounds _ _ h₁ (hc.trans hd).symm).1
  have := h.2.1
  omega

theorem outermost {u v w : V} (h : u < v) (k : v < w) (he : g.Attack u w) :
    ¬g.Horiz u v ∧ ¬g.Horiz v w := by
  have := g.cmp h
  have := g.cmp k
  unfold Attack at he
  constructor
  · intro hv
    have hv₀ : g.ct v = g.ct u + 1 := by
      unfold ct
      rw [hv.2.1,hv.2.2]
      omega
    exact g.consecutive hv (g.col w) (by grind) (by grind)
  · intro hv
    have hv₀ : g.ct w = g.ct v + 1 := by
      unfold ct
      rw [hv.2.1,hv.2.2]
      omega
    exact g.consecutive hv (g.col u) (by grind) (by grind)

theorem horizontal_less (B : Setoid T) {a b : V} (h : g.Horiz a b) :
    Stock.Interval (fun u v => g.graph B u v ∧ ¬(u = a ∧ v = b)) := by
  constructor
  · intro u v he
    exact g.earlier he.1.1
  intro u v w hu hv he hk
  have ht := (g.ordinary B).close hu hv he.1 (hk.imp And.left And.left)
  have ho := g.outermost hu hv he.1.1
  exact ⟨⟨ht.1,by rintro ⟨rfl,rfl⟩; exact ho.1 h⟩,
    ht.2,by rintro ⟨rfl,rfl⟩; exact ho.2 h⟩

end Grid

end Cumulants

end
end CommutingLifts
