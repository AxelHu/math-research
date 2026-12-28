module
public import CommutingLifts.CumulantsFinite

/-!
# Coefficient recursion for the exact power of the Hilbert denominator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Series
open Degree Finset Polynomial
open scoped Classical

variable {s a d : ℕ}

abbrev Terms (s a d : ℕ) := Mon (Fin s) a d

def put (c : ℕ) (x : Fin s →₀ ℕ) : Fin (s+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (α := fun _ => ℕ) c x)

@[simp] theorem put_head (c : ℕ) (x : Fin s →₀ ℕ) : put c x 0 = c := by
  simp [put]

@[simp] theorem put_tail (c : ℕ) (x : Fin s →₀ ℕ) (i : Fin s) :
    put c x i.succ = x i := by simp [put]

def tail (x : Fin (s+1) →₀ ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => x i.succ

@[simp] theorem tail_val (x : Fin (s+1) →₀ ℕ) (i : Fin s) : tail x i = x i.succ := by
  simp [tail]

theorem split (x : Fin (s+1) →₀ ℕ) : x.degree = x 0 + (tail x).degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.degree_eq_sum]
  simp only [tail_val]

theorem degree_put (c : ℕ) (x : Fin s →₀ ℕ) : (put c x).degree = c + x.degree := by
  rw [split]
  simp [Finsupp.degree_eq_sum]

def absent (s a d : ℕ) :
    {x : Terms (s+1) a d // x.val 0 = 0} ≃ Terms s a d where
  toFun x := ⟨tail x.val.val,by
    have h := x.val.property
    rw [split,x.property,zero_add] at h
    exact h⟩
  invFun x := ⟨⟨put 0 x.val,by rw [degree_put,zero_add,x.property]⟩,put_head _ _⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    cases i using Fin.cases
    · exact (put_head _ _).trans x.property.symm
    · exact (put_tail _ _ _).trans (tail_val _ _)
  right_inv x := by
    apply Subtype.ext
    ext i
    exact (tail_val _ _).trans (put_tail _ _ _)

def present (s a d : ℕ) :
    {x : Terms (s+1) a (d+1) // ¬x.val 0 = 0} ≃ Terms (s+1) a d where
  toFun x := ⟨put (x.val.val 0 - 1) (tail x.val.val),by
    have h := x.val.property
    have := x.property
    rw [split] at h
    rw [degree_put]
    omega⟩
  invFun x := ⟨⟨put (x.val 0+1) (tail x.val),by
    have h := x.property
    rw [split] at h
    rw [degree_put]
    omega⟩,by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    change put _ (tail (put _ (tail x.val.val))) i = x.val.val i
    cases i using Fin.cases
    · simp only [put_head]
      have := x.property
      omega
    · simp
  right_inv x := by
    apply Subtype.ext
    ext i
    change put _ (tail (put _ (tail x.val))) i = x.val i
    cases i using Fin.cases <;> simp

def count (s a d : ℕ) : ℤ := Fintype.card (Terms s a d)

theorem succ (s a d : ℕ) : count (s+1) a (d+1) = count s a (d+1) + count (s+1) a d := by
  have he := Fintype.card_congr (Equiv.sumCompl
    (fun x : Terms (s+1) a (d+1) => x.val 0 = 0))
  rw [Fintype.card_sum, Fintype.card_congr (absent s a (d+1)),
    Fintype.card_congr (present s a d)] at he
  unfold count
  rw [← he,Nat.cast_add]

theorem constant (s a : ℕ) : count (s+1) a 0 = count s a 0 := by
  have he := Fintype.card_congr (Equiv.sumCompl
    (fun x : Terms (s+1) a 0 => x.val 0 = 0))
  have : IsEmpty {x : Terms (s+1) a 0 // ¬x.val 0 = 0} := by
    constructor
    intro x
    have h := x.val.property
    have := x.property
    rw [split] at h
    omega
  rw [Fintype.card_sum, Fintype.card_congr (absent s a 0),
    show Fintype.card {x : Terms (s+1) a 0 // ¬x.val 0 = 0} = 0 from Fintype.card_eq_zero,
    add_zero] at he
  exact congrArg Nat.cast he.symm

theorem none (a d : ℕ) : count 0 a d = if d = a then 1 else 0 := by
  unfold count
  by_cases h : d = a
  · subst d
    let e : Terms 0 a a ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨0,by simp⟩
      left_inv := by intro x; apply Subtype.ext; ext i; exact Fin.elim0 i
      right_inv := fun x => by cases x; rfl }
    rw [Fintype.card_congr e]
    simp
  · have : IsEmpty (Terms 0 a d) := by
      constructor
      intro x
      have he := x.property
      rw [Finsupp.degree_eq_sum] at he
      exact h (by simpa using he.symm)
    simp [h]

end Series

end Cumulants

end
end CommutingLifts
