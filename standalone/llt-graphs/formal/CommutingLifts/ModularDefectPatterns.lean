module
public import CommutingLifts.ModularDefectInitial

/-!
# The possible first four rows of a ballot sequence with a descent at one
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


variable (H : 4 ≤ n)

theorem count_one (w : Fin n → Fin m) (a : Fin m) :
    removed w 1 a = if w (x₀ H) = a then 1 else 0 := by
  simpa only [show (x₀ H).val = 0 from rfl,removed_zero,zero_add] using
    (removed_next (w := w) (x₀ H) a)

theorem count_two (w : Fin n → Fin m) (a : Fin m) :
    removed w 2 a = (if w (x₀ H) = a then 1 else 0) +
      (if w (x₁ H) = a then 1 else 0) := by
  simpa only [show (x₁ H).val = 1 from rfl,count_one H] using
    (removed_next (w := w) (x₁ H) a)

theorem count_three (w : Fin n → Fin m) (a : Fin m) :
    removed w 3 a = (if w (x₀ H) = a then 1 else 0) +
      (if w (x₁ H) = a then 1 else 0) +
      (if w (x₂ H) = a then 1 else 0) := by
  simpa only [show (x₂ H).val = 2 from rfl,count_two H] using
    (removed_next (w := w) (x₂ H) a)

theorem count_four (w : Fin n → Fin m) (a : Fin m) :
    removed w 4 a = (if w (x₀ H) = a then 1 else 0) +
      (if w (x₁ H) = a then 1 else 0) +
      (if w (x₂ H) = a then 1 else 0) +
      (if w (x₃ H) = a then 1 else 0) := by
  simpa only [show (x₃ H).val = 3 from rfl,count_three H] using
    (removed_next (w := w) (x₃ H) a)

theorem prior (h : Ballot lam w) (x : Fin n) (i : Fin m) (hi : i < w x) :
    removed w x.val (w x) < removed w x.val i := by
  have e := h.2 (x.val+1) x.isLt hi.le
  simp only [removed_next,hi.ne',ite_true,ite_false,add_zero] at e
  exact e

theorem first_row (h : Ballot lam w) : (w (x₀ H)).val = 0 := by
  by_contra! e
  have g := prior h (x₀ H) ⟨0,by omega⟩ (by change 0 < (w (x₀ H)).val;omega)
  simp only [x₀,removed_zero,lt_self_iff_false] at g

theorem second_row (h : Ballot lam w) (e : w (x₀ H) < w (x₁ H)) :
    (w (x₁ H)).val = 1 := by
  have := first_row H h
  by_contra! k
  let v : Fin m := ⟨1,by omega⟩
  have hv : v.val = 1 := rfl
  have g := prior h (x₁ H) v (by omega)
  rw [show (x₁ H).val = 1 by rfl,count_one H,count_one H] at g
  split_ifs at g <;> omega

theorem third_row (h : Ballot lam w) (e : w (x₀ H) < w (x₁ H)) :
    (w (x₂ H)).val = 0 ∨ (w (x₂ H)).val = 2 := by
  have := first_row H h
  have := second_row H h e
  by_cases k : (w (x₂ H)).val ≤ 1
  · left
    by_contra! g
    have t := prior h (x₂ H) (w (x₀ H)) (by omega)
    rw [show (x₂ H).val = 2 by rfl,count_two H,count_two H] at t
    split_ifs at t <;> omega
  right
  by_contra! f
  let v : Fin m := ⟨2,by omega⟩
  have hv : v.val = 2 := rfl
  have t := prior h (x₂ H) v (by omega)
  rw [show (x₂ H).val = 2 by rfl,count_two H,count_two H] at t
  split_ifs at t <;> omega

theorem fourth_low (h : Ballot lam w) (e : w (x₀ H) < w (x₁ H))
    (k : (w (x₂ H)).val = 0) : (w (x₃ H)).val ≤ 2 := by
  have := first_row H h
  have := second_row H h e
  by_contra! f
  let v : Fin m := ⟨2,by omega⟩
  have hv : v.val = 2 := rfl
  have t := prior h (x₃ H) v (by omega)
  rw [show (x₃ H).val = 3 by rfl,count_three H,count_three H] at t
  split_ifs at t <;> omega

theorem fourth_high (h : Ballot lam w) (e : w (x₀ H) < w (x₁ H))
    (k : (w (x₂ H)).val = 2) :
    (w (x₃ H)).val = 0 ∨ 2 < (w (x₃ H)).val := by
  have := first_row H h
  have := second_row H h e
  by_contra! f
  have t := prior h (x₃ H) (w (x₀ H)) (by omega)
  rw [show (x₃ H).val = 3 by rfl,count_three H,count_three H] at t
  split_ifs at t <;> omega

end Tableau

end ModularDefect

end
end CommutingLifts
