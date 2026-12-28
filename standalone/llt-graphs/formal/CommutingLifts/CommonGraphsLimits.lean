module
public import CommutingLifts.CommonGraphsGaussian

/-!
# Extremal and stable coefficients of the binary word enumerator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Block
open Net
variable {n a t k d : ℕ}

theorem vanish (h : a < k) (d : ℕ) : gauss a k d = 0 := by
  induction a generalizing k d with
  | zero => rw [gauss,ite_eq_right (by omega)]
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k => simp [gauss,ih (k:=k+1) (by omega),ih (k:=k) (by omega)]

theorem constant (h : k ≤ a) : gauss a k 0 = 1 := by
  induction a generalizing k with
  | zero => rw [show k = 0 by omega,zero]; rfl
  | succ a ih =>
    cases k with
    | zero => rw [zero]; rfl
    | succ k =>
      rw [gauss]
      rcases eq_or_lt_of_le (show k ≤ a by omega) with rfl|l
      · rw [vanish (by omega),Nat.sub_self,ite_eq_left le_rfl,ih le_rfl,zero_add]
      rw [ite_eq_right (by omega),add_zero,ih (by omega)]

theorem line (h : a ≥ k + d) : gauss a k d = gauss (k+d) k d := by
  induction a with
  | zero => rw [show k+d=0 by omega]
  | succ a ih =>
    rcases eq_or_lt_of_le h with e|l
    · rw [e]
    cases k with
    | zero => simp
    | succ k => rw [gauss,ite_eq_right (by omega),add_zero,ih (by omega)]

theorem upper (hd : k*(a-k) < d) : gauss a k d = 0 := by
  induction a generalizing k d with
  | zero =>
    rw [gauss]
    simp [hit,show 0 ≠ d by omega]
  | succ a ih =>
    cases k with
    | zero =>
      rw [zero]
      simp [hit,show 0 ≠ d by omega]
    | succ k =>
      by_cases h : a < k
      · exact vanish (by omega) _
      rw [gauss,ih (by
        have := Nat.mul_le_mul_left (k+1) (show a-(k+1) ≤ a+1-(k+1) by omega)
        omega),zero_add]
      split
      · rw [Nat.succ_sub_succ_eq_sub,Nat.succ_mul] at hd
        exact ih (by omega)
      rfl

theorem highest (h : k ≤ a) : gauss a k (k*(a-k)) = 1 := by
  induction a generalizing k with
  | zero => rw [show k=0 by omega,zero_mul,constant (le_refl 0)]
  | succ a ih =>
    cases k with
    | zero => rw [zero_mul,constant h]
    | succ k =>
      by_cases he : a=k
      · subst a
        rw [Nat.sub_self,mul_zero,constant h]
      have l : k < a := by omega
      rw [gauss]
      have ht : (k+1) * (a-(k+1)) < (k+1)*(a+1-(k+1)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [upper ht,zero_add,Nat.succ_sub_succ_eq_sub,Nat.succ_mul,ite_eq_left (by omega),
        Nat.add_sub_cancel,ih l.le]

theorem padded_upper (hd : ∀ i ≤ k, i*(a-i) < d) (t : ℕ) : padded a t k d = 0 := by
  induction t generalizing k with
  | zero => rw [padded,upper (hd k le_rfl)]
  | succ t ih =>
    cases k with
    | zero => rw [padded_zero,← zero a,upper (hd 0 le_rfl)]
    | succ k =>
      rw [padded,ih hd,ih (fun i h => hd i (by omega)),add_zero]

theorem third_top {j : ℕ} (hj : 3 ≤ j) (t : ℕ) :
    padded (j+3) t 3 (3*j) = 1 ∧ padded (j+3) t 2 (3*j) = 0 := by
  have h (u : ℕ) : padded (j+3) u 2 (3*j) = 0 := by
    apply padded_upper
    intro i hi
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> omega
  refine ⟨?_,h t⟩
  induction t with
  | zero =>
    have := highest (show 3 ≤ j+3 by omega)
    simpa [padded] using this
  | succ t ih => rw [padded,ih,h t,add_zero]

end Block

end CommonGraphs

end
end CommutingLifts
