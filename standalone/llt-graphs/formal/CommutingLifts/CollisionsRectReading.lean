module
public import CommutingLifts.CollisionsRectPathSum

/-!
# Reading the threshold partitions of a semistandard rectangle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


abbrev Cell (b c : ℕ) := Fin b × Fin c

def Occupied (u : Shape b c) (a : Cell b c) := a.2.val < (u a.1).val

def Legal (w : Cell b c → Fin n) :=
  (∀ i, Monotone fun j => w (i,j)) ∧ ∀ j, StrictMono fun i => w (i,j)

abbrev Tableau (b c n : ℕ) := {w : Cell b c → Fin n // Legal w}

theorem subset_iff (u v : Fin (c+1)) :
    u ≤ v ↔ ∀ j : Fin c, j.val < u.val → j.val < v.val := by
  constructor
  · exact fun h _ hj => lt_of_lt_of_le hj h
  · intro h
    by_contra he
    have hl : v.val < u.val := lt_of_not_ge he
    exact (lt_irrefl v.val) (h ⟨v.val,by omega⟩ hl)

theorem width_eq (u v : Shape b c) (h : ∀ a, Occupied u a ↔ Occupied v a) : u = v := by
  funext i
  exact le_antisymm ((subset_iff _ _).mpr fun j => (h (i,j)).mp)
    ((subset_iff _ _).mpr fun j => (h (i,j)).mpr)

def initialRow (w : Cell b c → Fin n) (k : Fin (n+1)) (i : Fin b) : Finset (Fin c) :=
  univ.filter (fun j => (w (i,j)).val < k.val)

def rows (w : Cell b c → Fin n) (k : Fin (n+1)) : Shape b c :=
  fun i => ⟨(initialRow w k i).card,Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

variable (w : Tableau b c n)

theorem read_cut (k : Fin (n+1)) (a : Cell b c) :
    Occupied (rows w.val k) a ↔ (w.val a).val < k.val := by
  rcases a with ⟨i,j⟩
  change j.val < (initialRow w.val k i).card ↔ _
  constructor
  · intro hj
    by_contra h
    have hs : initialRow w.val k i ⊆ Iio j := by
      intro l hl
      apply mem_Iio.mpr
      by_contra he
      exact h (lt_of_le_of_lt (w.property.1 i (le_of_not_gt he)) (mem_filter.mp hl).2)
    exact hj.not_ge ((card_le_card hs).trans_eq (Fin.card_Iio j))
  · intro he
    have hs : Iic j ⊆ initialRow w.val k i := by
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (w.property.1 i (mem_Iic.mp hl)) he⟩
    exact (Fin.card_Iic j).symm.trans_le (card_le_card hs)

theorem first_rows : rows w.val 0 = 0 := by
  apply width_eq
  intro a
  rw [read_cut]
  simp [Occupied]

theorem final_rows : rows w.val (Fin.last n) = full b c := by
  apply width_eq
  intro a
  rw [read_cut]
  exact iff_of_true (w.val a).isLt a.2.isLt

theorem next_rows (k : Fin n) : Step (rows w.val k.castSucc) (rows w.val k.succ) := by
  constructor
  · intro i
    apply (subset_iff _ _).mpr
    intro j h
    exact (read_cut _ _ (i,j)).mpr (lt_trans ((read_cut w _ (i,j)).mp h) (Nat.lt_succ_self _))
  intro i l hi
  apply (subset_iff _ _).mpr
  intro j h
  apply (read_cut w _ (i,j)).mpr
  have hv : (w.val (l,j)).val ≤ k.val := Nat.le_of_lt_succ ((read_cut w _ (l,j)).mp h)
  exact lt_of_lt_of_le (w.property.2 j hi) hv

def trace : Trail n 0 (full b c) := ⟨rows w.val,first_rows w,final_rows w,next_rows w⟩

end Rect

end Collisions

end
end CommutingLifts
