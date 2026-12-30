module
public import CommutingLifts.MatroidTestsBag
public import CommutingLifts.CumulantsPlane

/-!
# Separated attacking groups as actual French skew rook strips
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

abbrev OrderCode (s : ℕ) := Clr s ≃ Fin (s + 1)

/-- Groups are separated by a gap of at least three in content.
The bit shifts a label clockwise through a cut in the circular order. -/
structure Rooks (s : ℕ) (V : Type*) where
  tag : V → Clr s
  level : V → ℕ
  bit : V → Fin 2
  unique : ∀ i j, tag i = tag j → level i = level j → i = j

namespace Rooks

variable {s : ℕ} {V : Type*} (R : Rooks s V) (o : OrderCode s)

def skew : Skew V (Fin (s+1)) where
  tag i := o (R.tag i)
  x i := 2 * (R.level i : ℤ) + (R.bit i).val
  y i := -2 * (R.level i : ℤ)
  unique {i j} ht _ hy := R.unique i j (o.injective ht) (by omega)
  rectangle i j ht a b hi hj ki kj := by
    have h := R.unique i j (o.injective ht) (by omega)
    subst j
    exact ⟨i,rfl,by omega,by omega⟩

def before (i j : V) : Prop :=
  (o (R.tag i) < o (R.tag j) ∧ R.bit i = R.bit j) ∨
  (o (R.tag j) < o (R.tag i) ∧ R.bit i < R.bit j)

variable [Fintype V]
open Grid ColorTable

def setting : (R.skew o).grid.Setting s where
  c := o.symm
  b _ := 0
  ok _ := Nat.zero_le _

theorem valid {L : Type*} [LinearOrder L] (w : V → L) :
    (R.skew o).grid.Valid w := by
  constructor
  · rintro i j ⟨hc,hy⟩
    change -2 * (R.level i : ℤ) = -2 * (R.level j : ℤ) + 1 at hy
    omega
  · rintro i j ⟨ht,hx,hy⟩
    change o (R.tag i) = o (R.tag j) at ht
    change -2 * (R.level i : ℤ) = -2 * (R.level j : ℤ) at hy
    have he := R.unique i j (o.injective ht) (by omega)
    exact le_of_eq (congrArg w he)

theorem ct (i : V) :
    (R.skew o).grid.ct i = 4 * (R.level i : ℤ) + (R.bit i).val := by
  refine ((R.skew o).content i).trans ?_
  change 2 * (R.level i : ℤ) + (R.bit i).val - -2 * (R.level i : ℤ) = _
  omega

def arrow (i j : V) (t : Pairs (Fin (s+1))) : Prop :=
  (R.skew o).grid.original t i j

theorem arrow_iff (i j : V) (t : Pairs (Fin (s+1))) :
    R.arrow o i j t ↔
      R.level i = R.level j ∧ R.before o i j ∧
      s(o (R.tag i),o (R.tag j)) = s(t.val.1,t.val.2) := by
  erw [arrow, Grid.original, R.ct o i, R.ct o j, before, Sym2.eq_iff]
  change ((o (R.tag i) = t.val.1 ∧ o (R.tag j) = t.val.2 ∧ _) ∨
    (o (R.tag j) = t.val.1 ∧ o (R.tag i) = t.val.2 ∧ _)) ↔ _
  rcases t with ⟨⟨a,b⟩,hab⟩
  change a < b at hab
  simp only
  omega

end Rooks

end MatroidTests

end
end CommutingLifts
