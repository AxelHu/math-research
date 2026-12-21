import SpreadProjections.Expectation

/-! Construct the tilted path law directly from the conditional A,U recursion. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


/-- A finite spatial filtration, an initial event, and two observed nonnegative
energies. The sole conditional equation is on the original, untilted law. -/
structure Tilt (Ω H : Type*) [Fintype Ω] (J : ℕ) where
  μ : Law Ω
  cell : ℕ → Ω → H
  nested : Nested cell J
  E : Ω → Prop
  initial : Known (cell 0) E
  A : ℕ → Ω → ℝ
  U : ℕ → Ω → ℝ
  seenA : ∀ i ≤ J, Known (cell i) (A i)
  seenU : ∀ i < J, Known (cell i) (U i)
  Upos : ∀ i < J, ∀ x, 0 ≤ U i x
  leA : ∀ i < J, ∀ x, U i x ≤ A i x
  terminal : ∀ x, 0 ≤ A J x
  recursion : ∀ i < J, ∀ x, 0 < μ.w x →
    μ.conditional (cell i) (A (i+1)) x = 2 * A i x - U i x

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

def denom (i : ℕ) (x : Ω) := 2 * D.A i x - D.U i x

def factor (i : ℕ) (x : Ω) :=
  if D.denom i x = 0 then 1 else D.A (i+1) x / D.denom i x

def start (x : Ω) := if D.E x then D.A 0 x else 0

def delta := D.μ.ev D.start

def weight (n : ℕ) (x : Ω) := D.start x * ∏ i ∈ range n, D.factor i x

theorem A_nonneg (i : ℕ) (hi : i ≤ J) (x : Ω) : 0 ≤ D.A i x := by
  rcases hi.eq_or_lt with rfl | hi
  · exact D.terminal x
  · exact (D.Upos i hi x).trans (D.leA i hi x)

theorem denom_ge {i : ℕ} (hi : i < J) (x : Ω) : D.A i x ≤ D.denom i x := by
  unfold denom
  linarith [D.leA i hi x]

theorem weight_nonneg {n : ℕ} (hn : n ≤ J) (x : Ω) : 0 ≤ D.weight n x := by
  apply mul_nonneg
  · unfold start
    split
    · exact D.A_nonneg 0 (Nat.zero_le J) x
    · exact le_rfl
  · refine prod_nonneg fun i hi => ?_
    have hi' : i < J := (mem_range.mp hi).trans_le hn
    unfold factor
    split
    · exact zero_le_one
    · exact div_nonneg (D.A_nonneg _ hi' x) ((D.A_nonneg i hi'.le x).trans (D.denom_ge hi' x))

theorem weight_succ (n : ℕ) (x : Ω) :
    D.weight (n+1) x = D.weight n x * D.factor n x := by
  rw [weight, weight, prod_range_succ, mul_assoc]

theorem denom_known {i} (hi : i < J) : Known (D.cell i) (D.denom i) := by
  intro x y h
  rw [denom, denom, D.seenA i hi.le x y h, D.seenU i hi x y h]

theorem weight_known {n} (hn : n ≤ J) : Known (D.cell n) (D.weight n) := by
  intro x y h
  have h0 := D.nested 0 n (Nat.zero_le n) hn x y h
  have hs : D.start x = D.start y := by
    rw [start, start, D.initial x y h0, D.seenA 0 (Nat.zero_le J) x y h0]
  rw [weight, weight, hs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hij := mem_range.mp hi
  have hi' := hij.trans_le hn
  rw [factor, factor, D.denom_known hi' x y (D.nested i n hij.le hn x y h),
    D.seenA (i+1) hi' x y (D.nested (i+1) n hij hn x y h)]

/-- Division by zero in the additive correction is zero. This is exactly
the convention that the multiplicative factor is one on a null denominator. -/
theorem factor_add (i : ℕ) (x : Ω) : D.factor i x =
    1 + (D.denom i x)⁻¹ * (D.A (i+1) x - D.denom i x) := by
  rw [factor]
  split
  next hz => simp [hz]
  next hz => field_simp; ring

theorem conditional_factor {i} (hi : i < J) {x} (hx : 0 < D.μ.w x) :
    D.μ.conditional (D.cell i) (D.factor i) x = 1 := by
  let F := D.cell i
  have hk : Known F (fun y => (D.denom i y)⁻¹) :=
    fun y z h => congrArg Inv.inv (D.denom_known hi y z h)
  rw [show D.factor i = _ from funext (D.factor_add i), Law.conditional,
    Law.ev_add, Law.ev_const]
  have hp := D.μ.pull_out F hk (fun y => D.A (i+1) y - D.denom i y) hx
  unfold Law.conditional F at hp
  rw [hp, Law.ev_sub, D.μ.known_fibre _ (D.denom_known hi) hx]
  have he := D.recursion i hi x hx
  unfold Law.conditional at he
  rw [he, denom]
  ring

theorem weight_total [Fintype H] {n} (hn : n ≤ J) : D.μ.ev (D.weight n) = D.delta := by
  induction n with
  | zero => rw [show D.weight 0 = D.start from funext fun x => by simp [weight]]; rfl
  | succ n ih =>
    rw [show D.weight (n+1) = _ from funext (D.weight_succ n),
      D.μ.replace_by_conditional _ (D.weight_known (Nat.le_of_succ_le hn))]
    exact (D.μ.ev_congr (B := D.weight n) (fun x hx => by
      rw [D.conditional_factor hn hx, mul_one])).trans (ih (Nat.le_of_succ_le hn))

def law [Fintype H] (hd : 0 < D.delta) : Law Ω where
  w x := D.μ.w x * D.weight J x / D.delta
  nonneg x := div_nonneg (mul_nonneg (D.μ.nonneg x) (D.weight_nonneg le_rfl x)) hd.le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact (congrArg (· * D.delta⁻¹) (D.weight_total le_rfl)).trans (mul_inv_cancel₀ hd.ne')

end Tilt

end SpreadProjections
