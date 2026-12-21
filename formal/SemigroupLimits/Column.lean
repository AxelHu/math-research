import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# One column of a finite system of incidences

Only two rows meeting the column are used for Cauchy--Schwarz.
All other incident rows are bounded pointwise by their counting
ℓ² norms. Rows not meeting the column retain their original values.
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {I A : Type*} [Fintype I] [Fintype A]

theorem peel_rows (F : I → ℝ) {p q : I} (hpq : p ≠ q) :
    ∏ i, F i = (F p * F q) * ∏ i ∈ (univ.erase p).erase q, F i := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.mpr ⟨hpq.symm, mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ _)]

theorem two_rows (F : I → A → ℝ) (R : I → ℝ)
    (hF : ∀ i a, 0 ≤ F i a) (hR : ∀ i, 0 ≤ R i)
    (hb : ∀ i a, F i a ≤ R i) {p q : I} (hpq : p ≠ q)
    (hp : R p = √(∑ a, F p a ^ 2)) (hq : R q = √(∑ a, F q a ^ 2)) :
    ∑ a, ∏ i, F i a ≤ ∏ i, R i := by
  let T := (univ.erase p).erase q
  calc
    _ ≤ ∑ a, (F p a * F q a) * ∏ i ∈ T, R i := by
      apply sum_le_sum
      intro a _
      rw [peel_rows (fun i => F i a) hpq]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hF p a) (hF q a))
      exact prod_le_prod (fun i _ => hF i a) (fun i _ => hb i a)
    _ ≤ (R p * R q) * ∏ i ∈ T, R i := by
      rw [← sum_mul, hp, hq]
      exact mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt univ (F p) (F q))
        (prod_nonneg (fun i _ => hR i))
    _ = _ := (peel_rows R hpq).symm

/-- A row ignoring the coordinate is evaluated at a fixed filler. -/
def columnNorm (d : A) (hit : Prop) (f : A → ℝ) : ℝ :=
  √(∑ a, if ¬hit → a = d then f a ^ 2 else 0)

theorem columnNorm_sq (d : A) (hit : Prop) (f : A → ℝ) :
    columnNorm d hit f ^ 2 = ∑ a, if ¬hit → a = d then f a ^ 2 else 0 := by
  apply Real.sq_sqrt
  apply sum_nonneg
  intro i _
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem columnNorm_hit (d : A) {hit : Prop} (h : hit) (f : A → ℝ) :
    columnNorm d hit f = √(∑ a, f a ^ 2) := by
  simp [columnNorm, h]

theorem columnNorm_bound (d : A) {hit : Prop} (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (h : ¬hit → ∀ a, f a = f d) (a : A) :
    f a ≤ columnNorm d hit f := by
  by_cases ht : hit
  · rw [columnNorm_hit d ht]
    exact (Real.le_sqrt (hf a) (sum_nonneg (fun _ _ => sq_nonneg _))).mpr
      (single_le_sum (s := univ) (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))
  · rw [h ht a]
    simp [columnNorm, ht, Real.sqrt_sq (hf d)]

end
end SemigroupLimits
