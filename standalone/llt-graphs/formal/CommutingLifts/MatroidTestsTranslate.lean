module
public import CommutingLifts.MatroidTestsSmall
public import CommutingLifts.MatroidTestsJoin

/-!
# Isolating a translated statistic by adding one pair
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

namespace Rooks

variable {s k : ℕ} (o : OrderCode s)

theorem orient (e : Edge s) (he : e ∈ edges ⊤) :
    ∃ a b : Clr s, o a < o b ∧ e = s(a,b) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hne : o a ≠ o b := fun h => he.1 (o.injective h)
    rcases hne.lt_or_gt with h|h
    · exact ⟨a,b,h,rfl⟩
    · exact ⟨b,a,h,Sym2.eq_swap⟩

theorem pair_op (e : Edge s) (he : e ∈ edges ⊤) :
    ∃ R : Rooks s (Fin 2), ∀ (f : Bag s → ℤ) (x y : ℤ),
      R.test o f x y = (x^2+x*y+y^2)*f 0 + x*y*f (one e) := by
  obtain ⟨a,b,h,rfl⟩ := orient o e he
  have hne : a ≠ b := fun he => h.ne (congrArg o he)
  let R : Rooks s (Fin 2) := ⟨![a,b], fun _ => 0, fun _ => 0, by
    intro i j ht _
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hne]⟩
  exact ⟨R, pairs o R rfl (.inl ⟨h,rfl⟩)⟩

def EqualAt (o : OrderCode s) (k : ℕ) (f : Bag s → ℤ) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (R : Rooks s V), Function.Surjective R.tag →
    Fintype.card V ≤ k → R.test o f 2 1 = R.test o f 1 2

theorem translate (f : Bag s → ℤ) (h : EqualAt o (k+2) f) (e : Edge s)
    (he : e ∈ edges ⊤) : EqualAt o k (fun m => f (one e + m)) := by
  obtain ⟨P,hP⟩ := pair_op o e he
  intro V _ R hr hc
  have h₁ := h R hr (by omega)
  have h₂ := h (P.join R) (P.surj R hr) (by simp; omega)
  rw [join_test, join_test, hP, hP] at h₂
  simp only [zero_add, h₁] at h₂
  linarith

theorem shift {I : Type*} (U : Finset I) (tag : I → Edge s)
    (ht : ∀ i ∈ U, tag i ∈ edges ⊤) (f : Bag s → ℤ)
    (h : EqualAt o (k+2*U.card) f) :
    EqualAt o k (fun m => f ((∑ i ∈ U, one (tag i)) + m)) := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    simp only [sum_empty, zero_add]
    rw [card_empty, mul_zero, add_zero] at h
    exact h
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ, ← add_assoc] at h
    have hh := translate o f h (tag i) (ht i (mem_insert_self ..))
    simp only [sum_insert hi, add_assoc]
    exact ih (fun j hj => ht j (mem_insert_of_mem hj)) _ hh

end Rooks

end MatroidTests

end
end CommutingLifts
