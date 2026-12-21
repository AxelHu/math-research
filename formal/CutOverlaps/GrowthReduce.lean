import CutOverlaps.GrowthBound

/-! Remove common polynomial factors one root at a time.
This permits continuation of a quotient identity from a
small witness set without a pole assumption elsewhere. -/

noncomputable section
open Set Polynomial
namespace CutOverlaps.Growth

variable {S : Set ℂ} {f : ℂ → ℂ} {P Q : ℂ[X]}

theorem cancel {z : ℂ} (v : ∀ x ∈ S, Q.eval x ≠ 0 ∧ P.eval x = f x*Q.eval x)
    (p : P.eval z = 0) (q : Q.eval z = 0) :
    ∀ x ∈ S, (divide Q z).eval x ≠ 0 ∧
      (divide P z).eval x = f x * (divide Q z).eval x := by
  intro x hx
  obtain ⟨nz,value⟩ := v x hx
  have a := divide_mul P z x
  have b := divide_mul Q z x
  rw [p,sub_zero,value] at a
  rw [q,sub_zero] at b
  constructor
  · intro bad
    rw [bad,mul_zero] at b
    exact nz b.symm
  have ne : x ≠ z := fun e => nz ((congrArg Q.eval e).trans q)
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [a,mul_left_comm,b]

theorem reduce (live : S.Nonempty) (n : ℕ) (bound : Q.natDegree ≤ n)
    (valid : ∀ x ∈ S, Q.eval x ≠ 0 ∧ P.eval x = f x*Q.eval x) :
    ∃ U V : ℂ[X], (∀ z, U.eval z = 0 → V.eval z ≠ 0) ∧
      ∀ x ∈ S, U.eval x = f x * V.eval x := by
  induction n generalizing P Q with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero bound)
    obtain ⟨x,hx⟩ := live
    refine ⟨P,Q,?_,fun u h => (valid u h).2⟩
    intro z _
    have positive := (valid x hx).1
    rw [eq,eval_C] at positive ⊢
    exact positive
  | succ n ih =>
    by_cases good : ∀ z, P.eval z = 0 → Q.eval z ≠ 0
    · exact ⟨P,Q,good,fun x h => (valid x h).2⟩
    push Not at good
    obtain ⟨z,p,q⟩ := good
    exact ih (Q := divide Q z) (by rw [degree]; omega) (cancel valid p q)

theorem Quotients.reduced {A : Type*} {g : A → ℂ → ℂ} (letters : Quotients g S)
    (live : S.Nonempty) (i : A) :
    ∃ P Q : ℂ[X], (∀ z, P.eval z = 0 → Q.eval z ≠ 0) ∧
    ∀ x ∈ S, P.eval x = g i x * Q.eval x := by
  obtain ⟨P,Q,v⟩ := letters i
  exact reduce (P := P) live Q.natDegree le_rfl (fun x hx =>
    ⟨(v x hx).1,((eq_div_iff (v x hx).1).mp (v x hx).2).symm⟩)

end CutOverlaps.Growth
