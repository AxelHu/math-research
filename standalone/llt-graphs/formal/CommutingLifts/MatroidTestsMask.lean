module
public import CommutingLifts.MatroidTestsBonferroni

/-!
# Ordinary mixed differences as the starting case of upper tails
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Cube Cube.Vertex Cube.Box Collisions Collisions.Staircase

namespace Band

variable {n m : ℕ} {K V : Type*} [Field K] {X : Box K n}

variable {D : Type*} [AddCommGroup D]

theorem delta (u : Vertex n) (x : D) :
    difference (fun v => if v = u then x else 0) = (-1 : ℤ)^weight u • x := by
  induction u with
  | nil => simp [difference,weight]
  | bit b u ih =>
    cases b
    · rw [by_sides]
      simp only [bit.injEq, Bool.true_eq_false,
        false_and, true_and, ite_false, difference_zero,sub_zero, weight]
      exact ih
    · rw [by_sides]
      simp only [bit.injEq, Bool.false_eq_true,
        false_and, true_and, ite_false, difference_zero,zero_sub, weight]
      rw [ih,pow_succ,mul_neg_one,neg_smul]

local instance vertices (n : ℕ) : Fintype (Vertex n) := Fintype.ofFinite _

theorem formula (k : ℕ) (f : Vertex n → D) :
    tail k f = ∑ u, if k ≤ weight u then (-1 : ℤ)^(weight u-k) • f u else 0 := by
  suffices ∀ b, n+1 ≤ k+b → window f k b =
      ∑ u, if k ≤ weight u then (-1 : ℤ)^(weight u-k) • f u else 0 from
    this _ (by omega : n+1 ≤ k+(n+1-k))
  intro b
  induction b generalizing k with
  | zero =>
    intro h
    rw [window]
    exact (sum_eq_zero fun u _ => ite_eq_right (by have := Cube.bound u; omega)).symm
  | succ b ih =>
    intro h
    rw [window,ih (k+1) (by omega)]
    change (∑ u ∈ univ.filter (fun x : Vertex n => weight x = k), f u) - _ = _
    rw [sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rcases lt_trichotomy (weight u) k with h|h|h
    · rw [ite_eq_right h.ne,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]
    · rw [h]
      simp
    · rw [ite_eq_right h.ne',ite_eq_left (by omega),ite_eq_left h.le,
        show weight u-k = weight u-(k+1)+1 by omega,pow_succ,mul_neg_one,neg_smul,zero_sub]

theorem tail_zero (f : Vertex n → D) : tail 0 f = difference f := by
  rw [formula]
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,← delta,← difference_sum]
  exact congrArg difference (funext fun u => by simp)

theorem weight_last (u : Vertex n) : weight u = n ↔ u = final n := by
  induction u with
  | nil => simp [weight,final]
  | bit b u ih =>
    cases b
    · simp only [weight,final,bit.injEq,Bool.false_eq_true,false_and,iff_false]
      have := Cube.bound u
      omega
    · simp [weight,final,ih]

theorem tail_last (f : Vertex n → D) : tail n f = f (final n) := by
  have he : level n n = {final n} := by
    ext u
    rw [member,weight_last,mem_singleton]
  rw [tail,show n+1-n = 1 by omega,window,window,he,sum_singleton,sub_zero]

end Band

end MatroidTests

end
end CommutingLifts
