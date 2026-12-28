module
public import CommutingLifts.CommonGraphsConstraints

/-!
# A shifted Pascal identity for recovering the total weight above a width threshold
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Pascal

variable {R : Type*} [CommRing R]

/-- Only values below n are used. The coefficients below the first
nonzero value of f vanish, so the missing low moments are unnecessary. -/
theorem expand (f : ℕ → R) {a : ℕ} (hf : ∀ i < a, f i = 0) (n : ℕ) :
    ∃ c : ℕ → R, (∀ j < a, c j = 0) ∧
      ∀ x < n, f x = ∑ j ∈ range n, c j * x.choose j := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    let z := f n - ∑ j ∈ range n, c j * n.choose j
    let d := fun j => if j = n then z else c j
    refine ⟨d,?_,?_⟩
    · intro j hj
      by_cases h : j = n
      · subst j
        have ht : ∑ i ∈ range n, c i * n.choose i = 0 :=
          sum_eq_zero fun i hi => by rw [hc i (lt_trans (mem_range.mp hi) hj),zero_mul]
        simp [d,z,hf _ hj,ht]
      simp [d,h,hc _ hj]
    intro x hx
    rw [sum_range_succ]
    have ht : ∑ j ∈ range n, d j * x.choose j = ∑ j ∈ range n, c j * x.choose j := by
      refine sum_congr rfl fun i hi => ?_
      simp [d,(mem_range.mp hi).ne]
    rw [ht,show d n = z by simp [d]]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with l|rfl
    · rw [Nat.choose_eq_zero_of_lt l,Nat.cast_zero,mul_zero,add_zero,he _ l]
    rw [Nat.choose_self,Nat.cast_one,mul_one,add_comm,sub_add_cancel]

def step (a l x : ℕ) := if a ≤ x then (x-a).choose l else 0

theorem succ (a l x : ℕ) :
    step a (l+1) (x+1) = step a l x + step a (l+1) x := by
  by_cases h : a ≤ x
  · simp only [step,ite_eq_left h,ite_eq_left (show a ≤ x+1 by omega),
      show x+1-a=x-a+1 by omega,Nat.choose_succ_succ']
  rw [step,step,step,ite_eq_right h,ite_eq_right h,add_zero]
  split
  · rw [show x+1-a=0 by omega,Nat.choose_zero_succ]
  rfl

theorem shift {a m : ℕ} (c : ℕ → R) (n : ℕ) (h : n < m)
    (he : ∀ x < m, (step a 0 x : R) = ∑ j ∈ range m, c j * x.choose j)
    (l : ℕ) :
    (step a l n : R) = ∑ j ∈ range m, c j * n.choose (j+l) := by
  induction l generalizing n with
  | zero => exact he n h
  | succ l ih =>
    induction n with
    | zero => simp [step,show ∀ j, j+l.succ = (j+l)+1 from fun _ => rfl]
    | succ n ih' =>
      rw [succ,Nat.cast_add,ih n (by omega),ih' (by omega),← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_add,← Nat.cast_add,← Nat.add_assoc j l 1,Nat.choose_succ_succ']

end Pascal

end CommonGraphs

end
end CommutingLifts
