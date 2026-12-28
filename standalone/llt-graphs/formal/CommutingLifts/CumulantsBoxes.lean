module
public import CommutingLifts.CumulantsGrid

/-!
# Recovering the ordered cells and occupied column endpoints from a skew set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

/-- An order-convex finite subset of a disjoint union of French
coordinate planes. No columns, endpoints or auxiliary orders are supplied. -/
structure Skew (V T : Type*) where
  tag : V → T
  x : V → ℤ
  y : V → ℤ
  unique : ∀ {u v}, tag u = tag v → x u = x v → y u = y v → u = v
  rectangle : ∀ u v, tag u = tag v → ∀ a b : ℤ, x u ≤ a → a ≤ x v →
    y u ≤ b → b ≤ y v → ∃ z, tag z = tag u ∧ x z = a ∧ y z = b

namespace Skew

open Finset
open scoped Classical
variable {V T : Type*} [LinearOrder T] (S : Skew V T)

def key (v : V) : T ×ₗ ℤ := toLex (S.tag v,-S.x v)
abbrev Col := Set.range S.key
def col : V → S.Col := Set.rangeFactorization S.key
def dia (c : S.Col) := (ofLex c.val).1
def abscissa (c : S.Col) := -(ofLex c.val).2

omit [LinearOrder T] in
@[simp] theorem tag_of (u) : S.dia (S.col u) = S.tag u := rfl

omit [LinearOrder T] in
@[simp] theorem x_of (u) : S.abscissa (S.col u) = S.x u := neg_neg _

omit [LinearOrder T] in
theorem column_eq {u v : V} (h : S.tag u = S.tag v) (k : S.x u = S.x v) :
    S.col u = S.col v := by
  apply Subtype.ext
  change S.key u = S.key v
  rw [key,key,h,k]

theorem col_lt {a b : S.Col} : a < b ↔
    S.dia a < S.dia b ∨ S.dia a = S.dia b ∧ S.abscissa b < S.abscissa a := by
  change a.val < b.val ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [dia,abscissa,neg_lt_neg_iff]

theorem ordered : Monotone S.dia := by
  intro a b h
  rcases h.lt_or_eq with h|rfl
  · exact (S.col_lt.mp h).elim (fun e => e.le) (fun e => e.1.le)
  · exact le_rfl

/-- The same boxes with the total order required by the spline proof. -/
def Cell (_S : Skew V T) := V

def orderKey (v : S.Cell) : ℤ ×ₗ S.Col := toLex (S.x v - S.y v, S.col v)

instance order : LinearOrder S.Cell := LinearOrder.lift' S.orderKey (by
  intro u v he
  have hc : S.col u = S.col v := congrArg (fun p => (ofLex p).2) he
  have hx : S.x u = S.x v := (S.x_of u).symm.trans ((congrArg S.abscissa hc).trans (S.x_of v))
  have hy : S.x u - S.y u = S.x v - S.y v := congrArg (fun p => (ofLex p).1) he
  exact S.unique (congrArg S.dia hc) hx (by omega))

variable [Fintype V]
instance cells : Fintype S.Cell := inferInstanceAs (Fintype V)

theorem nonempty (a : S.Col) : (univ.filter fun u => S.col u = a).Nonempty := by
  obtain ⟨u,hu⟩ := Set.rangeFactorization_surjective (f := S.key) a
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩

def bottom (a : S.Col) :=
  (Finset.exists_min_image _ S.y (S.nonempty a)).choose
def top (a : S.Col) :=
  (Finset.exists_max_image _ S.y (S.nonempty a)).choose

@[simp] theorem bottom_col (a : S.Col) : S.col (S.bottom a) = a :=
  (mem_filter.mp (Finset.exists_min_image _ S.y (S.nonempty a)).choose_spec.1).2

@[simp] theorem top_col (a : S.Col) : S.col (S.top a) = a :=
  (mem_filter.mp (Finset.exists_max_image _ S.y (S.nonempty a)).choose_spec.1).2

theorem low {a : S.Col} {v : V} (h : S.col v = a) : S.y (S.bottom a) ≤ S.y v :=
  (Finset.exists_min_image _ S.y (S.nonempty a)).choose_spec.2 v
    (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem high {a : S.Col} {v : V} (h : S.col v = a) : S.y v ≤ S.y (S.top a) :=
  (Finset.exists_max_image _ S.y (S.nonempty a)).choose_spec.2 v
    (mem_filter.mpr ⟨mem_univ _,h⟩)

end Skew

end Cumulants

end
end CommutingLifts
