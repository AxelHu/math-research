module
public import CommutingLifts.CollisionsRectReading

/-!
# Inverse reading by the first strip that contains each cell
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


variable (p : Trail n 0 (full b c))

theorem enters (z : Cell b c) :
    ∃ i : Fin n, ¬ Occupied (p.val i.castSucc) z ∧ Occupied (p.val i.succ) z := by
  by_contra h
  have he (j : Fin (n+1)) : ¬ Occupied (p.val j) z := by
    induction j using Fin.induction with
    | zero => rw [p.property.1]; simp [Occupied]
    | succ i ih => exact fun hi => h ⟨i,ih,hi⟩
  have hu := he (Fin.last n)
  rw [p.property.2.1] at hu
  exact hu z.2.isLt

def letter (z : Cell b c) := (enters p z).choose

theorem by_time (z : Cell b c) (i : Fin (n+1)) :
    Occupied (p.val i) z ↔ (letter p z).val < i.val := by
  have hm : Monotone p.val := Fin.monotone_iff_le_succ.mpr fun j => (p.property.2.2 j).1
  have he : ¬ Occupied (p.val (letter p z).castSucc) z ∧
      Occupied (p.val (letter p z).succ) z := (enters p z).choose_spec
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra hv
    have le : i ≤ (letter p z).castSucc := Nat.le_of_not_lt hv
    exact he.1 (lt_of_lt_of_le h (hm le z.1))
  · have le : (letter p z).succ ≤ i := h
    exact lt_of_lt_of_le he.2 (hm le z.1)

theorem write_legal : Legal (letter p) := by
  constructor
  · intro i j k hj
    let t := letter p (i,k)
    have he := (by_time p (i,k) t.succ).mpr (Nat.lt_succ_self _)
    have hh : Occupied (p.val t.succ) (i,j) := lt_of_le_of_lt hj he
    exact Nat.le_of_lt_succ ((by_time p (i,j) t.succ).mp hh)
  · intro j i k hi
    let t := letter p (k,j)
    have he := (by_time p (k,j) t.succ).mpr (Nat.lt_succ_self _)
    have hh : Occupied (p.val t.castSucc) (i,j) :=
      lt_of_lt_of_le he ((p.property.2.2 t).2 _ _ hi)
    exact (by_time p (i,j) t.castSucc).mp hh

def write : Tableau b c n := ⟨letter p,write_legal p⟩

theorem read_write : trace (write p) = p := by
  apply Subtype.ext
  funext k
  apply width_eq
  exact fun z => (read_cut (write p) k z).trans (by_time p z k).symm

theorem write_read (w : Tableau b c n) : write (trace w) = w := by
  apply Subtype.ext
  funext z
  let p := trace w
  have he (i : Fin (n+1)) : (letter p z).val < i.val ↔ (w.val z).val < i.val :=
    (by_time p z i).symm.trans (read_cut w i z)
  exact le_antisymm
    (Nat.le_of_lt_succ ((he (w.val z).succ).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((he (letter p z).succ).mp (Nat.lt_succ_self _)))

def correspondence (b c n : ℕ) : Tableau b c n ≃ Trail n 0 (full b c) :=
  ⟨trace,write,write_read,read_write⟩

end Rect

end Collisions

end
end CommutingLifts
