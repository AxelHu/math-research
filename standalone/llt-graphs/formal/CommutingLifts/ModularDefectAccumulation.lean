module
public import CommutingLifts.ModularDefectQuadratic

/-!
# Adding the quadratic terms over a rectangular set of successive inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


open Polynomial

def total (u : ℕ → ℕ) (r : ℕ) := ∑ t ∈ range r, (r-(t+1))*u t

theorem total_rec (u : ℕ → ℕ) (r : ℕ) :
    total u (r+1) = total u r + ∑ t ∈ range r, u t := by
  rw [total,total,sum_range_succ, Nat.sub_self, zero_mul,add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [show r+1-(t+1) = r-(t+1)+1 by omega,add_mul,one_mul]

variable {u : ℕ → ℕ} {M : ℕ} {F : ℕ → ℤ[X]} {r : ℕ}

theorem gap_eval
    (h : ∀ t, t+1 ≤ r → Alternant.Positive 2 (second F t) ∧
      quadratic (second F t) = (u t : ℤ)*M) :
    quadratic (gap F r) = ((∑ i ∈ range r, u i : ℕ) : ℤ)*M := by
  induction r with
  | zero => simp [gap]
  | succ r ih =>
    have hp := gap_pos (F := F) (r := r) fun t ht => (h t (by omega)).1
    rw [gap_rec,map_add,quadratic_mul_X hp,ih (fun t ht => h t (by omega)),(h r le_rfl).2,
        sum_range_succ,Nat.cast_add,add_mul]

theorem total_eval
    (h : ∀ t, t+2 ≤ r → Alternant.Positive 2 (second F t) ∧
      quadratic (second F t) = (u t : ℤ)*M) :
    quadratic (errorAt F r) = (total u r : ℤ)*M := by
  induction r with
  | zero => simp [total,errorAt,bracket]
  | succ r ih =>
    rw [error_rec,map_add,ih (fun t ht => h t (by omega)),
        gap_eval (u := u) (M := M) (r := r) (F := F) (fun t ht => h t (by omega)),
        total_rec,Nat.cast_add,add_mul]

theorem total_zero (u : ℕ → ℕ) (r : ℕ) :
    total u r = 0 ↔ ∀ t, t+2 ≤ r → u t = 0 := by
  constructor
  · intro he t ht
    have le := single_le_sum (f := fun k => (r-(k+1))*u k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : t < r))
    have hm : (r-(t+1))*u t = 0 := Nat.eq_zero_of_le_zero (le.trans he.le)
    exact (mul_eq_zero.mp hm).resolve_left (by omega)
  intro h
  apply sum_eq_zero
  intro t _
  by_cases e : t+2 ≤ r
  · rw [h t e,mul_zero]
  rw [show r-(t+1) = 0 by omega,zero_mul]

end Board

end ModularDefect

end
end CommutingLifts
