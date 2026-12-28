module
public import CommutingLifts.ModularDefectStepColumn
public import CommutingLifts.ModularDefectSquare

/-!
# Counting the exceptional vertices at a given step of the column compression
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Equiv

namespace Board

variable {n m : ℕ} {W : Board (Fin n)} {a b j : Fin n} {U : Finset (Fin n)}
    {L : Type*} [LinearOrder L]


def start (d : ℕ → ℕ) (i : Fin n) : Fin n := ⟨i.val-d i.val,by omega⟩

def losses (d : ℕ → ℕ) (i : ℕ) := d (i-1) + 1 - d i

variable {d : ℕ → ℕ} {J t : ℕ}
    (hd : Shape n d) (ht : t+2 ≤ d J) (he : j.val = J)
    (hb : b.val + (t+1) = J) (ha : a.val + (t+2) = J)

include hd in
theorem lost_count (h : a.val+1 = b.val) :
    (Ico (start d a) (start d b)).card = losses d b.val := by
  have := hd.bound _ a.isLt
  have := hd.bound _ b.isLt
  rw [Fin.card_Ico,losses,show b.val-1 = a.val by omega]
  simp only [start]
  omega

include hd ht he hb ha in
theorem column_twins :
    (partialColumn n d J t).Twins a b j (Ico (start d a) (start d b)) := by
  have hs := hd.slope b.val J (by omega) (by omega)
  have hl : (start d b).val ≤ a.val := by simp only [start];omega
  have lt : (start d a).val ≤ (start d b).val := by
    have := hd.slope a.val b.val (by omega) b.isLt
    simp only [start]
    omega
  refine ⟨(stepColumn hd ht he hb ha).tri,?_,?_,?_,?_⟩
  · intro x y hy
    unfold partialColumn
    split_ifs <;> omega
  · intro x hx
    obtain ⟨_,e⟩ := mem_Ico.mp hx
    omega
  · intro x hx hy
    have ra : a.val < J := by omega
    have rb : b.val < J := by omega
    simp only [partialColumn,ra.le,rb.le,ra.ne,rb.ne,ite_false,ite_true,mem_Ico,Fin.le_def,Fin.lt_def,start]
    simp only [start] at lt hl
    split_ifs <;> omega
  · intro y hy hz
    unfold partialColumn
    by_cases k : y.val < J
    · have := hd.slope y.val J k (by omega)
      simp only [k.le,k.ne,ite_true,ite_false]
      split_ifs <;> omega
    by_cases g : y.val = J
    · simp only [g,le_refl,ite_true]
      split_ifs <;> omega
    split_ifs <;> omega

include hd ht in
theorem step_value (hj : J < n) {lam : Fin m → ℕ} (hp : Antitone lam) :
    quadratic (second (fun t => (partialColumn n d J t).schur lam) t) =
    (losses d (J-(t+1)) : ℤ) * Tableau.square n lam := by
  have : d J ≤ J := hd.bound J hj
  let j : Fin n := ⟨J,hj⟩
  let a : Fin n := ⟨J-(t+2),by omega⟩
  let b : Fin n := ⟨J-(t+1),by omega⟩
  have hb : b.val + (t+1) = J := by simp only [b]; omega
  have ha : a.val + (t+2) = J := by simp only [a]; omega
  have he : j.val = J := rfl
  have h := Tableau.local_mass hp (column_twins hd ht he hb ha)
  rw [defect,endBoard,middle,column_add he hb,column_add he ha,
      lost_count hd (show a.val+1 = b.val by omega)] at h
  exact h

end Board

end ModularDefect

end
end CommutingLifts
