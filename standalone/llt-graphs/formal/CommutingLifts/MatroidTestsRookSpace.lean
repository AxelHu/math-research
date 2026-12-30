module
public import CommutingLifts.MatroidTestsRookWeight
public import CommutingLifts.CollisionsBooleanProjection
public import CommutingLifts.CollisionsPlacement

/-!
# Rook strips in the actual separated models
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Restrictions Stock Equiv MvPolynomial
namespace Rooks

variable {s n : ℕ} {V : Type} {K : Type*} [Fintype V] [Field K]
    (R : Rooks s V) (o : OrderCode s)

abbrev g := (R.skew o).grid

def label (onto : Function.Surjective R.tag) : Labelled (Fin (s+1)) where
  V := (R.skew o).Cell
  T := Fin (s+1)
  C := (R.skew o).Col
  name := Equiv.refl _
  grid := R.g o
  onto := o.surjective.comp onto
  b _ := 0
  ok _ := Nat.zero_le _

theorem column_inj : Function.Injective (R.g o).col := by
  intro i j h
  have hx := (R.skew o).col_iff.mp h
  change o (R.tag i) = o (R.tag j) ∧
    2 * (R.level i : ℤ) + (R.bit i).val = 2 * (R.level j : ℤ) + (R.bit j).val at hx
  exact R.unique i j (o.injective hx.1) (by omega)

theorem no_internal {i j : V} (ha : (R.g o).Attack i j) : R.tag i ≠ R.tag j := by
  intro he
  have h : R.level i = R.level j := by
    rcases ha with ⟨_,h⟩|⟨_,h⟩ <;> rw [R.ct o, R.ct o] at h <;> omega
  have hh := (R.g o).earlier ha
  exact hh.ne (R.unique i j he h)

theorem attack (i j : V) :
    (R.g o).Attack i j ↔ R.level i = R.level j ∧ R.before o i j := by
  have hs {a b : V} (h : (R.g o).col a < (R.g o).col b) :
      o (R.tag a) ≤ o (R.tag b) := (R.g o).sorted h.le
  have ht {a b : V} (h : o (R.tag a) < o (R.tag b)) :
      (R.g o).col a < (R.g o).col b :=
    lt_of_not_ge fun h' => h.not_ge ((R.g o).sorted h')
  constructor
  · intro h
    have hn := o.injective.ne (R.no_internal o h)
    rcases h with ⟨h,k⟩|⟨h,k⟩
    · rw [R.ct o, R.ct o] at k
      exact ⟨by omega, .inl ⟨lt_of_le_of_ne (hs h) hn,by omega⟩⟩
    · rw [R.ct o, R.ct o] at k
      exact ⟨by omega, .inr ⟨lt_of_le_of_ne (hs h) hn.symm,by omega⟩⟩
  · rintro ⟨h,⟨he,hb⟩|⟨he,hb⟩⟩
    · exact .inl ⟨ht he, by rw [R.ct o, R.ct o, h, hb]⟩
    · exact .inr ⟨ht he, by rw [R.ct o, R.ct o]; omega⟩

theorem diagram_column {U C T : Type*} [LinearOrder U] [LinearOrder C] [LinearOrder T]
    (g : Grid U C T) (p : MvPolynomial U K) :
    g.diagram K (g.column K p) = rename g.tag p := by
  have he : (g.diagram K).comp (g.column K) = rename g.tag := by
    ext v
    simp [Grid.diagram,Grid.column,Grid.tag]
  exact DFunLike.congr_fun he p

/-- With injective columns, alternation is trivial and the internal
denominator equals one. This identity holds on all word rows. -/
theorem project (f : Std V → MvPolynomial V K) (w : Std V) :
    (R.g o).project (standard (R.skew o).Cell) f w = rename (o ∘ R.tag) (f w) := by
  have hq (p : MvPolynomial (R.skew o).Col K) : (R.g o).quotient p = p := by
    simpa only [Boolean.unit_denominator (R.column_inj o), one_mul] using (R.g o).cancel p
  erw [Grid.project, hq, Grid.expand, Boolean.trivial_group (R.column_inj o), sum_singleton, act_one]
  simp only [map_one,Int.cast_one,Units.val_one,one_mul]
  exact diagram_column (R.g o) (f w)

end Rooks

end MatroidTests

end
end CommutingLifts
