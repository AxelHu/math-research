module
public import CommutingLifts.ModularDefectStandard
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Recovering every column and the descent index reversal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


variable (T : SYT lam n)

theorem earlier_cell (i : Fin m) (k l : Fin (lam i)) :
    T.val.symm ⟨i,k⟩ < T.val.symm ⟨i,l⟩ ↔ k < l := by
  rw [← not_le,← not_le (a := l)]
  apply not_congr
  constructor
  · intro h
    by_contra! e
    have he := le_antisymm (ordered_cells T ⟨i,k⟩ ⟨i,l⟩ le_rfl e.le) h
    have : k = l := by simpa using T.val.symm.injective he
    exact e.ne this
  exact fun h => ordered_cells T ⟨i,l⟩ ⟨i,k⟩ le_rfl h

theorem column_of_entry (x : Fin n) : removed (row T) x.val (row T x) = (T.val x).2.val := by
  rw [by_cells,row]
  have e : ∀ y : Cell lam, (∑ k : Fin (lam y.1),
      if (T.val.symm ⟨y.1,k⟩).val < (T.val.symm y).val then 1 else 0) = y.2.val := by
    rintro ⟨i,l⟩
    change (∑ k : Fin (lam i), if T.val.symm ⟨i,k⟩ < T.val.symm ⟨i,l⟩ then 1 else 0) = l.val
    simp_rw [earlier_cell]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have : (univ.filter (fun k : Fin (lam i) => k < l)) = Iio l := by ext; simp
    rw [this,Fin.card_Iio]
  simpa only [Equiv.symm_apply_apply] using e (T.val x)

theorem ofWord_row (ha : Antitone lam) : ofWord (row_ballot T ha) = T := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change put (row_ballot T ha) x = T.val x
  rw [put]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (column_of_entry T x)))

def reading (T : SYT lam n) := reverse (row T)

theorem reading_std (ha : Antitone lam) : standard lam (reading T) := by
  rw [std_iff,reading,reverse_reverse]
  exact row_ballot T ha

def readingEquiv (n : ℕ) (ha : Antitone lam) :
    SYT lam n ≃ {w : Fin n → Fin m // standard lam w} where
  toFun T := ⟨reading T,reading_std T ha⟩
  invFun w := ofWord (std_iff.mp w.property)
  left_inv T := by
    have gen {w : Fin n → Fin m} (hw : Ballot lam w) (he : w = row T) :
        ofWord hw = T := by
      subst w
      exact ofWord_row T ha
    apply gen
    exact reverse_reverse (row T)
  right_inv w := Subtype.ext (reverse_reverse _)

variable {R : Type*} [CommRing R] (z : Fin n × Fin n → R)

theorem descent_formula (ha : Antitone lam) :
    schurCoeff lam (enumerate (marking z)) = ∑ T : SYT lam n, marking z (reading T) := by
  rw [bialternant z ha]
  rw [sum_subtype _ (by intro w; simp : ∀ w, w ∈ univ.filter (standard lam) ↔ standard lam w)]
  exact (Fintype.sum_equiv (readingEquiv n ha) _ _ (fun _ => rfl)).symm

end Tableau

end ModularDefect

end
end CommutingLifts
