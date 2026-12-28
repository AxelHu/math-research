module
public import CommutingLifts.CollisionsFlag
public import CommutingLifts.CumulantsRegionalMinimum

/-!
# Induced subtuples, including their true pair minima
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)


abbrev Columns := {a : C // p (g.diag a)}

def part : Grid (g.Region p) (Columns g p) (Subtype p) where
  col v := ⟨g.col v.val,v.property⟩
  row v := g.row v.val
  diag a := ⟨g.diag a.val,a.property⟩
  x a := g.x a.val
  lo a := g.lo a.val
  hi a := g.hi a.val
  sorted _ _ h := g.sorted h
  bounds a b h he := g.bounds a.val b.val h (congrArg Subtype.val he)
  low v := g.low v.val
  high v := g.high v.val
  full a y h k := by
    obtain ⟨u,e,r⟩ := g.full a.val y h k
    exact ⟨⟨u,show p (g.diag (g.col u)) by rw [e]; exact a.property⟩,Subtype.ext e,r⟩
  between a b h he ht hx := by
    have hd : g.diag a.val = g.diag b.val := congrArg Subtype.val he
    obtain ⟨c,ha,hb,e⟩ := g.between a.val b.val h hd ht hx
    have ec : g.diag c = g.diag a.val :=
      le_antisymm ((g.sorted hb.le).trans_eq hd.symm) (g.sorted ha.le)
    exact ⟨⟨c,ec.symm ▸ a.property⟩,ha,hb,e⟩
  order u v := g.order u.val v.val

omit [Fintype T] [Fintype V] [Fintype C] in
theorem part_onto (hg : Function.Surjective g.tag) :
    Function.Surjective (part g p).tag := by
  rintro ⟨t,ht⟩
  obtain ⟨v,rfl⟩ := hg t
  exact ⟨⟨v,ht⟩,rfl⟩

omit [Fintype T] [Fintype V] [Fintype C] [Fintype L] in
theorem valid (u : g.Region p → L) : (part g p).Valid u ↔ g.legal u := by
  constructor
  · intro h
    exact ⟨fun i j he => h.vert i j ⟨Subtype.ext he.1,he.2⟩,
      fun i j he => h.horiz i j ⟨Subtype.ext he.1,he.2⟩⟩
  · rintro ⟨hv,hh⟩
    exact ⟨fun i j he => hv i j ⟨congrArg Subtype.val he.1,he.2⟩,
      fun i j he => hh i j ⟨congrArg Subtype.val he.1,he.2⟩⟩

omit [Fintype T] [Fintype V] [Fintype C] in
theorem original (t : Pairs (Subtype p)) (i j : g.Region p) :
    (part g p).original t i j ↔ g.original (forget t) i.val j.val := by
  simp only [Grid.original,Grid.tag,Grid.ct,part,forget,Subtype.ext_iff]

omit [Fintype T] [Fintype L] in
theorem inv (u : g.Region p → L) (t : Pairs (Subtype p)) :
    (part g p).inv u t = g.localInv u t := by
  rw [Grid.inv_eq,Grid.attacks,Grid.localInv,Fintype.card_subtype]
  simp_rw [original]

omit [Fintype T] [Fintype L] in
theorem restriction (u : V → L) (t : Pairs (Subtype p)) :
    (part g p).inv (g.onRegion p u) t = g.inv u (forget t) := by
  rw [inv,g.localInv_eq,g.inv_eq]

omit [Fintype T] in
theorem minimum (t : Pairs (Subtype p)) :
    (part g p).minimum t = g.minimum (forget t) :=
  restriction g p g.level t

variable {g} (D : g.Setting s)

def restrict : (part g p).Setting s where
  c i := D.c i.val
  b t := D.b (forget t)
  ok t := (D.ok _).trans_eq (minimum g p t).symm

omit [Fintype T] in
theorem inj (hc : Function.Injective D.c) : Function.Injective (restrict p D).c :=
  fun _ _ h => Subtype.ext (hc h)

end Split

end Collisions

end
end CommutingLifts
