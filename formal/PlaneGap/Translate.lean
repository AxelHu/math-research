import PlaneGap.Variance
import Mathlib.Tactic.Abel

/-! Translate the full system after replacing one independent input.
A finite abelian target includes the periodic grids of arbitrary finite depth. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B]

theorem cell_avg (P : Law A) (F : View A B) (j : ℕ) (b : B) :
    P.cell F j b = P.avg (fun a => if F.obs j a = b then 1 else 0) := by
  simp [cell, avg, sum_filter, mul_ite]

def uniform (G : Type*) [Fintype G] [Nonempty G] : Law G where
  p _ := (Fintype.card G : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem uniform_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ) (h : G) (he : ∀ r, f (r+h) = g r) :
    (uniform G).avg f = (uniform G).avg g := by
  unfold avg
  symm
  apply Fintype.sum_equiv (Equiv.addRight h)
  intro r
  change (Fintype.card G : ℝ)⁻¹ * g r = (Fintype.card G : ℝ)⁻¹ * f (r+h)
  rw [he]

end Law

namespace Shift

variable {I A B G : Type*} [DecidableEq I] [Fintype I] [AddCommGroup G]
  (c : I → A → G) (V : View G B)

def position (x : I → A) := ∑ i, c i (x i)

def view (r : G) : View (I → A) B where
  obs j x := V.obs j (position c x + r)
  initial _ _ := V.initial _ _
  refines hij _ _ hab := V.refines hij hab

theorem replace_pos (i : I) (a : A) (x : I → A) :
    position c (replaceAt i a x) = position c x + (c i a - c i (x i)) := by
  unfold position
  have he :
      ∑ j ∈ univ.erase i, c j (replaceAt i a x j) =
      ∑ j ∈ univ.erase i, c j (x j) := by
    apply sum_congr rfl
    intro j hj
    simp only [replaceAt, if_neg (mem_erase.mp hj).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => c j (x j))
    (mem_univ i), he]
  simp only [replaceAt, if_true]
  abel

theorem compare_pos (i : I) (a b : A) (x : I → A) (r : G) :
    position c (replaceAt i b x) + (r + (c i a - c i b)) =
    position c (replaceAt i a x) + r := by
  rw [replace_pos, replace_pos]
  abel

variable [Fintype A] [DecidableEq A] [DecidableEq B]
  (d : I → Law A) (hp : ∀ i a, 0 < (d i).p a)

theorem compare_cell (i : I) (a b : A) (r : G) (j : ℕ) (u : B) :
    ((Law.joint d).given _ (Schedule.coordinate_positive d hp i b)).cell
      (view c V (r + (c i a - c i b))) j u =
    ((Law.joint d).given _ (Schedule.coordinate_positive d hp i a)).cell
      (view c V r) j u := by
  rw [Law.cell_avg, Law.cell_avg, given_replace, given_replace]
  congr 1
  funext x
  simp only [view, compare_pos]
  split <;> simp_all

theorem compare_info (i : I) (x y : I → A) (r : G) (j : ℕ) :
    ((Law.joint d).given _ (Schedule.coordinate_positive d hp i (mix {i} x y i))).info
      (view c V (r + (c i (x i) - c i (y i)))) j (mix {i} x y) =
    ((Law.joint d).given _ (Schedule.coordinate_positive d hp i (x i))).info
      (view c V r) j x := by
  have he : mix {i} x y = replaceAt i (y i) x := by
    funext t
    by_cases h : t = i <;> simp [mix, replaceAt, h]
  have ha : replaceAt i (x i) x = x := by
    funext t
    by_cases h : t = i <;> simp [replaceAt,h]
  have hb : mix {i} x y i = y i := by simp [mix]
  unfold Law.info
  rw [hb, compare_cell c V d hp, he]
  simp only [view, compare_pos, ha]

end Shift

end PlaneGap
