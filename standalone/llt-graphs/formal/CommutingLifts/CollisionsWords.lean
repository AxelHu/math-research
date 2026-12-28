module
public import CommutingLifts.CollisionsExternal

/-!
# Bijection of valid word rows, respecting every retained weight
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


abbrev Index (g : Grid V C T) (L : Type*) [LinearOrder L] :=
  g.Tableau (Stock.all V L)

omit [Fintype V] [Fintype C] [Fintype T] [Fintype L] in
theorem valid_cut {w : Word V L} (hw : g.Valid (raw w)) :
    (part g p).Valid (raw (cut g p w)) := by
  rw [valid]
  exact ⟨fun i j => hw.vert i.val j.val,fun i j => hw.horiz i.val j.val⟩

omit [Fintype V] [Fintype C] [Fintype T] [Fintype L] in
theorem valid_whole {w : Word V L}
    (hl : (part g p).Valid (raw (cut g p w)))
    (hr : (part g (Outside p)).Valid (raw (cut g (Outside p) w))) :
    g.Valid (raw w) := by
  rw [valid] at hl hr
  constructor
  · intro i j h
    have he : g.tag i = g.tag j := congrArg g.diag h.1
    by_cases hi : p (g.tag i)
    · exact hl.1 ⟨i,hi⟩ ⟨j,he ▸ hi⟩ h
    · exact hr.1 ⟨i,hi⟩ ⟨j,he ▸ hi⟩ h
  · intro i j h
    by_cases hi : p (g.tag i)
    · exact hl.2 ⟨i,hi⟩ ⟨j,h.1 ▸ hi⟩ h
    · exact hr.2 ⟨i,hi⟩ ⟨j,h.1 ▸ hi⟩ h

def sideIndex (i : Index g L) : Index (part g p) L :=
  ⟨cut g p i.val,valid_cut g p i.property⟩

def indices (L : Type*) [LinearOrder L] :
    Index g L ≃ Index (part g p) L × Index (part g (Outside p)) L where
  toFun i := (sideIndex g p i,sideIndex g (Outside p) i)
  invFun z := ⟨paste g p z.1.val z.2.val,valid_whole g p
    (by rw [cut_paste]; exact z.1.property)
    (by rw [cut_other]; exact z.2.property)⟩
  left_inv i := Subtype.ext (paste_cut g p i.val)
  right_inv z := Prod.ext (Subtype.ext (cut_paste g p z.1.val z.2.val))
    (Subtype.ext (cut_other g p z.1.val z.2.val))

variable {g} (D : g.Setting s) (π : Part s)

def weight (i : Index g L) := D.w (Stock.all _ _) π i
def summand (i : Index g L) (e : Pairs T) :=
  if π (D.c e.val.1) (D.c e.val.2) then g.inv (raw i.val) e - D.b e else 0

omit [Fintype L] in
theorem weight_side (i : Index g L) :
    weight (restrict p D) π (sideIndex g p i) =
    ∑ e : Pairs (Subtype p), summand D π i (forget e) := by
  apply sum_congr rfl
  intro e _
  change (if π (D.c e.val.1.val) (D.c e.val.2.val) then
    (part g p).inv (g.onRegion p (raw i.val)) e - D.b (forget e) else 0) = _
  rw [restriction]
  rfl

omit [Fintype L] in
theorem weight_split (hp : Preserves p (Setoid.comap D.c π)) (i : Index g L) :
    weight D π i = weight (restrict p D) π (sideIndex g p i) +
      weight (restrict (Outside p) D) π (sideIndex g (Outside p) i) := by
  rw [weight_side,weight_side]
  refine sum_split p (summand D π i) ?_
  intro e
  by_cases h : π (D.c e.val.1) (D.c e.val.2)
  · exact Or.inl (hp _ _ h)
  · exact Or.inr (ite_eq_right h)

end Split

end Collisions

end
end CommutingLifts
