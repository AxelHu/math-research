module
public import CommutingLifts.CumulantsLLT

/-!
# Ordinary input partitions and their common ordered list of columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Input
open Finset Restrictions ColorTable
open scoped Classical
variable {s H n : ℕ}

/-- One ordinary partition per color in row notation, with trailing
zeros allowed. H may be zero, and any colors can be empty. -/
structure Rows (s H : ℕ) where
  len : Clr s → Fin H → ℕ
  decreasing : ∀ c, Antitone (len c)

namespace Rows

def number : Clr s → ℕ
  | none => 0
  | some i => i.val+1

theorem number_inj : Function.Injective (number (s := s)) := by
  intro c d h
  cases c <;> cases d <;> simp_all [number,Fin.ext_iff]

variable (A : Rows s H)
def width (c : Clr s) := univ.sup (A.len c)
abbrev Raw := (c : Clr s) × Fin (A.width c)
def Column := A.Raw
instance : Fintype A.Column := inferInstanceAs (Fintype A.Raw)

def color (t : A.Column) := (show A.Raw from t).1
def slot (t : A.Column) := (show A.Raw from t).2.val
def height (t : A.Column) := #{i | A.slot t < A.len (A.color t) i}

def key (t : A.Column) : ℤ ×ₗ ℕ ×ₗ ℕ :=
  toLex (-(A.height t : ℤ),toLex (number (A.color t),A.slot t))

instance : LinearOrder A.Column := LinearOrder.lift' A.key (by
  intro u v e
  have hc : A.color u = A.color v :=
    number_inj (congrArg (fun x => (ofLex (ofLex x).2).1) e)
  have hs : A.slot u = A.slot v := congrArg (fun x => (ofLex (ofLex x).2).2) e
  change (show A.Raw from u) = (show A.Raw from v)
  generalize (show A.Raw from u) = x at *
  generalize (show A.Raw from v) = y at *
  obtain ⟨c,i⟩ := x
  obtain ⟨d,j⟩ := y
  change c = d at hc
  subst d
  exact congrArg (Sigma.mk c) (Fin.ext hs))

theorem sorted : Antitone A.height := by
  intro u v h
  change A.key u ≤ A.key v at h
  rw [Prod.Lex.le_iff] at h
  simp only [key,ofLex_toLex] at h
  rcases h with h|⟨h,_⟩ <;> omega

theorem exists_row (t : A.Column) : 0 < A.height t := by
  have he : A.slot t < univ.sup (A.len (A.color t)) := (show A.Raw from t).2.isLt
  obtain ⟨i,hi,hl⟩ := Finset.lt_sup_iff.mp he
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hl⟩⟩

theorem height_le (t : A.Column) : A.height t ≤ H :=
  (card_filter_le _ _).trans_eq (card_fin _)

theorem rows_iff (t : A.Column) (i : Fin H) :
    i.val < A.height t ↔ A.slot t < A.len (A.color t) i := by
  constructor
  · intro hi
    by_contra! h
    have he : A.height t ≤ #(Iio i) := by
      apply card_le_card
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun hij =>
        (mem_filter.mp hj).2.not_ge ((A.decreasing _ hij).trans h))
    rw [Fin.card_Iio] at he
    omega
  · intro h
    have he : #(Iic i) ≤ A.height t := by
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,h.trans_le (A.decreasing _ (mem_Iic.mp hj))⟩
    rw [Fin.card_Iic] at he
    omega

end Rows
end Input

end Cumulants

end
end CommutingLifts
