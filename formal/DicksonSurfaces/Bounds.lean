import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Numerical rows of the two averaging arguments. -/

noncomputable section
namespace DicksonSurfaces

def weight (A δ : ℝ) := δ^2 * (A-1) / A^2
def principal (A δ : ℝ) := 1-δ+δ/A

theorem weight_anti {B A : ℝ} (δ : ℝ) (hb : 2 ≤ B) (h : B ≤ A) :
    weight A δ ≤ weight B δ := by
  have b : 0 < B := by linarith
  have a := b.trans_le h
  have aux : 0 ≤ A*B-A-B := by nlinarith [mul_le_mul_of_nonneg_right hb a.le]
  unfold weight
  apply (div_le_div_iff₀ (by positivity : 0 < A^2) (by positivity : 0 < B^2)).2
  nlinarith only [mul_nonneg (sq_nonneg δ) (mul_nonneg (sub_nonneg.mpr h) aux)]

/-- An orbit certificate: the principal coefficient dominates the other
phases, is covered by the first divisor average, and the variance factor
does not exceed its row bound. -/
def row (A δ p w : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ δ/A ≤ principal A δ ∧
  principal A δ ≤ 2/5*p ∧ weight A δ ≤ w

theorem row_of_base {B A δ p w : ℝ} (hb : 2 ≤ B) (h : B ≤ A)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (u : principal B δ ≤ 2/5*p)
    (v : weight B δ ≤ w) : row A δ p w := by
  have b : 0 < B := by linarith
  refine ⟨hd, hd', ?_, ?_, (weight_anti δ hb h).trans v⟩
  · unfold principal
    linarith
  · exact (add_le_add_right (div_le_div_of_nonneg_left hd b h) _).trans u

theorem distinct_characters (A : ℝ) :
    (5 ≤ A → row A 1 (1/2) (8/25*(1/2))) ∧
    (25 ≤ A → row A 1 (1/3) (8/25*(1/3))) ∧
    (5 ≤ A → row A 0 (5/2) (1/400)) ∧
    (25 ≤ A → row A (1/4) 2 (1/400)) ∧
    (125 ≤ A → row A (5/12) (3/2) (1/400)) ∧
    (625 ≤ A → row A (5/8) 1 (1/400)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    exact row_of_base (by norm_num) h (by norm_num) (by norm_num)
      (by norm_num [principal]) (by norm_num [weight])

theorem pair_block (A : ℝ) :
    (5 ≤ A → row A 1 (1/2) (4/25)) ∧
    (5 ≤ A → row A 0 (5/2) (3/200)) ∧
    (5 ≤ A → row A (1/4) 2 (3/200)) ∧
    (25 ≤ A → row A (5/12) (3/2) (3/200)) ∧
    (25 ≤ A → row A (5/8) 1 (3/200)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    exact row_of_base (by norm_num) h (by norm_num) (by norm_num)
      (by norm_num [principal]) (by norm_num [weight])

theorem triple_only {A : ℝ} (h : 5 ≤ A) :
    row A (1/4) 2 (1/100) := by
  exact row_of_base (by norm_num) h (by norm_num) (by norm_num)
    (by norm_num [principal]) (by norm_num [weight])

end DicksonSurfaces
