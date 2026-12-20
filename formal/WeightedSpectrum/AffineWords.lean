import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two families of actual affine contractions. The outermost letter
comes first. Symbols have unrestricted natural digits, with the bounds
recorded by validity of the word. -/

noncomputable section
namespace WeightedSpectrum.Affine

structure System where
  a : ℕ
  b : ℕ
  d : ℕ
  d_two : 2 ≤ d
  d_lt : d < a
  stable : 2 * a ≤ b + 1

inductive Letter where
  | high : ℕ → Letter
  | low : ℕ → Letter
  deriving DecidableEq

open Letter
abbrev Word := List Letter

@[simp] def highs : Word → ℕ
  | [] => 0
  | high _ :: w => highs w + 1
  | low _ :: w => highs w

@[simp] def lows : Word → ℕ
  | [] => 0
  | high _ :: w => lows w
  | low _ :: w => lows w + 1

@[simp] theorem highs_append (u v : Word) : highs (u ++ v) = highs u + highs v := by
  induction u with
  | nil => simp
  | cons e u ih =>
    cases e <;> simp [ih]
    omega

@[simp] theorem lows_append (u v : Word) : lows (u ++ v) = lows u + lows v := by
  induction u with
  | nil => simp
  | cons e u ih =>
    cases e <;> simp [ih]
    omega

theorem counts_length (w : Word) : highs w + lows w = w.length := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e <;> simp <;> omega

namespace System
variable (S : System)

theorem a_pos : 0 < S.a := by
  have := S.d_two
  have := S.d_lt
  omega
theorem a_lt : S.a < S.b := by
  have := S.stable
  have := S.d_two
  have := S.d_lt
  omega
theorem b_pos : 0 < S.b := S.a_pos.trans S.a_lt
theorem d_pos : 0 < S.d := lt_of_lt_of_le (by decide) S.d_two
theorem a_real : 0 < (S.a : ℝ) := by exact_mod_cast S.a_pos
theorem b_real : 0 < (S.b : ℝ) := by exact_mod_cast S.b_pos
theorem d_real : 0 < (S.d : ℝ) := by exact_mod_cast S.d_pos

@[simp] def valid : Letter → Prop
  | high j => j < S.b
  | low i => i < S.d

def Valid (w : Word) : Prop := ∀ e ∈ w, S.valid e

@[simp] theorem valid_nil : S.Valid [] := by simp [Valid]

@[simp] theorem valid_cons (e : Letter) (w : Word) :
    S.Valid (e :: w) ↔ S.valid e ∧ S.Valid w := by simp [Valid]

@[simp] theorem valid_append (u v : Word) :
    S.Valid (u ++ v) ↔ S.Valid u ∧ S.Valid v := by
  simp only [Valid, List.mem_append, or_imp, forall_and]

@[simp] def letter : Letter → ℝ → ℝ
  | high j, x => (S.a * x + j) / S.b
  | low i, x => (x + i) / S.a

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

theorem letter_range {e : Letter} (he : S.valid e) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    S.letter e x ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨hx0, hx2⟩ := hx
  have ha := S.a_real
  have hb := S.b_real
  cases e with
  | high j =>
    have hu : 2 * (S.a : ℝ) + j ≤ 2 * S.b := by
      have h : 2 * S.a + j ≤ 2 * S.b := by
        have := S.stable
        change j < S.b at he
        omega
      exact_mod_cast h
    simp only [letter]
    exact ⟨by positivity, (div_le_iff₀ hb).mpr (by nlinarith)⟩
  | low i =>
    have hu : 2 + (i : ℝ) ≤ S.a := by
      have h : 2 + i ≤ S.a := by
        have := S.d_lt
        change i < S.d at he
        omega
      exact_mod_cast h
    simp only [letter]
    exact ⟨by positivity, (div_le_iff₀ ha).mpr (by linarith)⟩

theorem act_range {w : Word} (hw : S.Valid w) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    S.act w x ∈ Set.Icc (0 : ℝ) 2 := by
  induction w with
  | nil => exact hx
  | cons e w ih =>
    obtain ⟨he, hw'⟩ := (S.valid_cons e w).mp hw
    exact S.letter_range he (ih hw')

def ratio (h l : ℕ) : ℝ := ((S.a : ℝ) / S.b) ^ h * (1 / (S.a : ℝ)) ^ l

theorem ratio_pos (h l : ℕ) : 0 < S.ratio h l := by
  have := S.a_real
  have := S.b_real
  unfold ratio
  positivity

theorem ratio_add (h l h' l' : ℕ) :
    S.ratio (h+h') (l+l') = S.ratio h l * S.ratio h' l' := by
  simp only [ratio, pow_add]
  ring

theorem act_affine (w : Word) (x : ℝ) :
    S.act w x = S.act w 0 + S.ratio (highs w) (lows w) * x := by
  induction w with
  | nil => simp [ratio]
  | cons e w ih =>
    rw [act_cons, act_cons, ih]
    cases e <;> simp only [letter, ratio, highs, lows, pow_succ] <;> ring

theorem overlap_valid : S.Valid [high 1, low 0] ∧ S.Valid [high 0, low 1] := by
  have := S.d_two
  have := S.d_lt
  have := S.a_lt
  simp
  omega

/-- The two different valid words represent exactly the same map. -/
theorem overlap (x : ℝ) :
    S.act [high 1, low 0] x = S.act [high 0, low 1] x := by
  have ha := S.a_real.ne'
  have hb := S.b_real.ne'
  simp only [act_cons, act_nil, letter, Nat.cast_zero, Nat.cast_one]
  field_simp
  ring

end System
end WeightedSpectrum.Affine
