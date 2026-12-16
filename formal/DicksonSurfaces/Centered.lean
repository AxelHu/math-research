import DicksonSurfaces.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Intersection-number form of centering the orbit at the principal phase. -/

noncomputable section
namespace DicksonSurfaces

theorem one_orbit {δ A s b : ℝ} (ha : 1 ≤ A)
    (diagonal : -A*s ≤ b) :
    -(δ^2*(s-2*(s/A)+s/A)) ≤ weight A δ * b := by
  have a : 0 < A := by linarith
  have w : 0 ≤ weight A δ := by
    unfold weight
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left diagonal w)
  apply le_of_eq
  unfold weight
  field_simp
  ring

/-- Compatible phases have equal intersection, incompatible ones give zero. -/
theorem two_orbits {x c p q a t : ℝ} (hx : 0 ≤ x)
    (ht : t ≤ 1) (h : a = t*x) (hp : p = a) (hq : q = a)
    (e : c = x-p-q+a) : 0 ≤ c := by
  linarith [mul_le_of_le_one_left hx ht]

variable {ι : Type*}

/-- The whole negative square is no larger than the sum of the row prices. -/
theorem center (s : Finset ι) (C : ι → ι → ℝ) (A δ b : ι → ℝ)
    (diag : ∀ i ∈ s, -C i i ≤ weight (A i) (δ i) * b i)
    (mix : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ C i j) :
    -(∑ i ∈ s, ∑ j ∈ s, C i j) ≤ ∑ i ∈ s, weight (A i) (δ i)*b i := by
  classical
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => le_trans ?_ (diag i hi)
  apply neg_le_neg
  rw [← Finset.add_sum_erase s (fun j => C i j) hi]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
    mix i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.mem_erase.mp hj).1))

end DicksonSurfaces
