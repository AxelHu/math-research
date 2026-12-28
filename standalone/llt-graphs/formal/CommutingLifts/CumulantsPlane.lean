module
public import CommutingLifts.CumulantsBoxes

/-!
# All grid axioms from the rectangle property of French skew sets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Skew
open scoped Classical

variable {V T : Type*} [LinearOrder T] [Fintype V] (S : Skew V T)

theorem inside (a b : S.Col) (h : S.dia a = S.dia b) (x y : ℤ)
    (h₁ : S.abscissa b ≤ x) (h₂ : x ≤ S.abscissa a)
    (h₃ : S.y (S.bottom b) ≤ y) (h₄ : y ≤ S.y (S.top a)) :
    ∃ z, S.tag z = S.dia b ∧ S.x z = x ∧ S.y z = y := by
  have hb : S.tag (S.bottom b) = S.dia b := congrArg S.dia (S.bottom_col b)
  have ha : S.tag (S.top a) = S.dia a := congrArg S.dia (S.top_col a)
  have xb := S.x_of (S.bottom b)
  have xa := S.x_of (S.top a)
  rw [S.bottom_col] at xb
  rw [S.top_col] at xa
  obtain ⟨z,hz⟩ := S.rectangle _ _ (hb.trans (ha.trans h).symm) x y
    (xb.symm.le.trans h₁) (h₂.trans xa.le) h₃ h₄
  exact ⟨z,hz.1.trans hb,hz.2⟩

omit [Fintype V] [LinearOrder T] in
theorem belongs {u : V} {a : S.Col} (h : S.tag u = S.dia a)
    (k : S.x u = S.abscissa a) : S.col u = a := by
  obtain ⟨v,rfl⟩ := Set.rangeFactorization_surjective (f := S.key) a
  exact S.column_eq h (k.trans (S.x_of v))

theorem endpoints {a b : S.Col} (h : a < b) (ht : S.dia a = S.dia b) :
    S.abscissa b < S.abscissa a ∧ S.y (S.bottom a) ≤ S.y (S.bottom b) ∧
      S.y (S.top a) ≤ S.y (S.top b) := by
  have hx := ((S.col_lt.mp h).resolve_left (not_lt.mpr ht.ge)).2
  refine ⟨hx,?_,?_⟩
  · by_contra! hh
    have hy := hh.le.trans (S.high (S.bottom_col a))
    obtain ⟨z,hz,hx',hy'⟩ := S.inside a b ht _ _ hx.le le_rfl le_rfl hy
    have := S.low (S.belongs (hz.trans ht.symm) hx')
    omega
  · by_contra! hh
    have hy := (S.low (S.top_col b)).trans hh.le
    obtain ⟨z,hz,hx',hy'⟩ := S.inside a b ht _ _ le_rfl hx.le hy le_rfl
    have := S.high (S.belongs hz hx')
    omega

def grid : Grid S.Cell S.Col T where
  col := S.col
  row := S.y
  diag := S.dia
  x := S.abscissa
  lo c := S.y (S.bottom c)
  hi c := S.y (S.top c)
  sorted := S.ordered
  bounds _ _ := S.endpoints
  low _ := S.low rfl
  high _ := S.high rfl
  full a y h₁ h₂ := by
    obtain ⟨z,hz,hx,hy⟩ := S.inside a a rfl _ _ le_rfl le_rfl h₁ h₂
    exact ⟨z,S.belongs hz hx,hy⟩
  between a b _ h hy hx := by
    obtain ⟨z,hz,he,_⟩ := S.inside a b h (S.abscissa b + 1) _
      (by omega) hx.le le_rfl hy
    have ht : S.dia (S.col z) = S.dia b := hz
    have hk := (S.x_of z).trans he
    exact ⟨S.col z,S.col_lt.mpr (.inr ⟨h.trans ht.symm,by omega⟩),
      S.col_lt.mpr (.inr ⟨ht,by omega⟩),hk⟩
  order u v := by
    change S.orderKey u < S.orderKey v ↔ _
    rw [orderKey,orderKey,Prod.Lex.toLex_lt_toLex,S.x_of u,S.x_of v]

@[simp] theorem content (v : S.Cell) : S.grid.ct v = S.x v - S.y v :=
  congrArg (· - S.y v) (S.x_of v)

omit [LinearOrder T] [Fintype V] in
theorem col_iff {u v : V} : S.col u = S.col v ↔ S.tag u = S.tag v ∧ S.x u = S.x v :=
  ⟨fun h => ⟨congrArg S.dia h,(S.x_of u).symm.trans ((congrArg S.abscissa h).trans
    (S.x_of v))⟩,fun h => S.column_eq h.1 h.2⟩

end Skew

end Cumulants

end
end CommutingLifts
