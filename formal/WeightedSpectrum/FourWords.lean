import WeightedSpectrum.AffineProducts

/-! The order-1/17 example with four affine maps of the unit interval.
The two letters carrying a binary digit are distinct neutral steps. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset

inductive Letter where
  | high
  | low
  | bit (d : Fin 2)
  deriving DecidableEq

open Letter
abbrev Word := List Letter
abbrev Label := Affine.Label

def alphabet : Finset Letter := {high, low, bit 0, bit 1}

@[simp] theorem mem_alphabet (e : Letter) : e ∈ alphabet := by
  cases e with
  | high | low => simp [alphabet]
  | bit j =>
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl|rfl <;> simp [alphabet]

theorem alphabet_sum (f : Letter → ℝ) :
    ∑ e ∈ alphabet, f e = f high + f low + f (bit 0) + f (bit 1) := by
  simp [alphabet]
  ring

def weight (p : Letter → ℝ) : Word → ℝ
  | [] => 1
  | e :: w => p e * weight p w

@[simp] theorem weight_nil (p : Letter → ℝ) : weight p [] = 1 := rfl
@[simp] theorem weight_cons (p : Letter → ℝ) (e : Letter) (w : Word) :
    weight p (e :: w) = p e * weight p w := rfl

@[simp] theorem weight_append (p : Letter → ℝ) (w v : Word) :
    weight p (w ++ v) = weight p w * weight p v := by
  induction w with
  | nil => simp
  | cons e w ih => simp [ih, mul_assoc]

theorem weight_pos {p : Letter → ℝ} (hp : ∀ e, 0 < p e) (w : Word) :
    0 < weight p w := by
  induction w with
  | nil => simp
  | cons e w ih => exact mul_pos (hp e) ih

structure Law where
  prob : Letter → ℝ
  pos : ∀ e, 0 < prob e
  total : ∑ e ∈ alphabet, prob e = 1

structure System where
  a : ℕ
  k : ℕ
  two : 2 ≤ a
  lt : a < 2^k

namespace System
variable (S : System)

def b : ℕ := 2^S.k
def rate : ℝ := ((S.b : ℝ) - 1) / S.b

theorem a_ge : (2 : ℝ) ≤ S.a := by exact_mod_cast S.two
theorem a_pos : (0 : ℝ) < S.a := lt_of_lt_of_le (by norm_num) S.a_ge
theorem a_lt : (S.a : ℝ) < S.b := by exact_mod_cast S.lt
theorem b_pos : (0 : ℝ) < S.b := S.a_pos.trans S.a_lt
theorem k_pos : 1 ≤ S.k := by
  by_contra! h
  have h' := S.lt
  rw [show S.k = 0 by omega, pow_zero] at h'
  have := S.two
  omega

theorem b_eq : (S.b : ℝ) = 2^S.k := by simp [b]

@[simp] def letter : Letter → ℝ → ℝ
  | high, x => S.a * x / S.b
  | low, x => x / S.a
  | bit d, x => (x + d.val) / 2

@[simp] def factor : Letter → ℝ
  | high => S.a / (S.b : ℝ)
  | low => 1 / (S.a : ℝ)
  | bit _ => 1/2

def act : Word → ℝ → ℝ
  | [], x => x
  | e :: w, x => S.letter e (act w x)

@[simp] theorem act_nil (x : ℝ) : S.act [] x = x := rfl
@[simp] theorem act_cons (e : Letter) (w : Word) (x : ℝ) :
    S.act (e :: w) x = S.letter e (S.act w x) := rfl
theorem act_append (u v : Word) (x : ℝ) : S.act (u ++ v) x = S.act u (S.act v x) := by
  induction u with
  | nil => rfl
  | cons e u ih => simp only [List.cons_append, act_cons, ih]

theorem letter_range (e : Letter) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    S.letter e x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0,hx1⟩ := hx
  have ha := S.a_pos
  have hb := S.b_pos
  cases e with
  | high =>
    simp only [letter]
    exact ⟨by positivity, (div_le_iff₀ hb).mpr (by nlinarith [S.a_lt])⟩
  | low =>
    simp only [letter]
    exact ⟨by positivity, (div_le_iff₀ ha).mpr (by linarith [S.a_ge])⟩
  | bit d =>
    have hd : (d.val : ℝ) ≤ 1 := by
      exact_mod_cast (show d.val ≤ 1 by omega)
    simp only [letter]
    exact ⟨by positivity, by linarith⟩

theorem act_range (w : Word) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    S.act w x ∈ Set.Icc (0 : ℝ) 1 := by
  induction w with
  | nil => exact hx
  | cons e w ih => exact S.letter_range e ih

theorem act_affine (w : Word) (x : ℝ) :
    S.act w x = S.act w 0 + weight S.factor w * x := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [act_cons, act_cons, ih]
    cases e <;> simp only [letter, weight_cons, factor] <;> ring

theorem rate_bounds : 1/2 ≤ S.rate ∧ S.rate < 1 := by
  have hb := S.b_pos
  unfold rate
  rw [le_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith [S.a_ge, S.a_lt]

theorem factor_bounds (e : Letter) :
    0 < S.factor e ∧ S.factor e ≤ S.rate ∧ 1 ≤ S.b * S.factor e := by
  have ha := S.a_pos
  have hb := S.b_pos
  have hlt := S.a_lt
  have hge := S.a_ge
  cases e with
  | high =>
    have h : (S.a : ℝ)+1 ≤ S.b := by exact_mod_cast S.lt
    simp only [factor, rate]
    refine ⟨by positivity, (div_le_div_iff_of_pos_right hb).mpr (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ hb.ne']
    linarith
  | low =>
    simp only [factor]
    refine ⟨by positivity, le_trans ?_ S.rate_bounds.1, ?_⟩
    · rw [div_le_iff₀ ha]
      linarith
    · rw [← mul_div_assoc, le_div_iff₀ ha]
      linarith
  | bit d =>
    simp only [factor]
    exact ⟨by norm_num, S.rate_bounds.1, by linarith⟩

theorem factor_pos (e : Letter) : 0 < S.factor e := (S.factor_bounds e).1

theorem word_contraction (w : Word) :
    weight S.factor w ≤ S.rate^w.length := by
  have hr : 0 ≤ S.rate := by linarith [S.rate_bounds.1]
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [weight_cons, List.length_cons, pow_succ']
    exact mul_le_mul (S.factor_bounds e).2.1 ih (weight_pos S.factor_pos w).le hr

def output (w : Word) : Label := (weight S.factor w, S.act w 0)

theorem output_eq_iff {w u : Word} :
    S.output w = S.output u ↔ Set.EqOn (S.act w) (S.act u) (Set.Icc (0 : ℝ) 1) := by
  constructor
  · intro h x _
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    rw [S.act_affine w x, S.act_affine u x, h1, h2]
  · intro h
    have hz := h (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    have he := h (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    rw [S.act_affine w 1, S.act_affine u 1, hz, mul_one, mul_one] at he
    exact Prod.ext (add_left_cancel he) hz

end System
end WeightedSpectrum.Four
