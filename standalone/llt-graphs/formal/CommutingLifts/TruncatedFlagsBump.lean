module
public import CommutingLifts.TruncatedFlagsLeading

/-!
# Comparing adjacent complete coefficients after one occupied level is raised
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TruncatedFlags

open Finset
open scoped Classical

namespace Cut

variable {I : Type*} [Fintype I] [DecidableEq I] (v : I → Row) (l : I → ℕ) (θ : ℕ)

def adjust (j : I) (i : I) := if i = j then (v i).bump (l i) else v i
def extend (j : I) (i : I) := if i = j then l i + 1 else l i

omit [Fintype I] in
theorem fits_adjust (j : I) (h : fits v l) : fits (adjust v l j) (extend l j) := by
  intro i
  unfold adjust extend
  split
  · exact Row.fits_bump _ (h i)
  · exact h i

theorem size_adjust (j : I) : selected (adjust v l j) = selected v := by
  refine sum_congr rfl fun i _ => ?_
  unfold adjust
  split <;> rfl

theorem limit_extend (j : I) (k : ℕ) :
    limit (extend l j) θ k = limit l θ k + if θ ≤ l j then 1 else 0 := by
  have point (i : I) :
      extend l j i - θ = l i - θ + if i = j then (if θ ≤ l j then 1 else 0) else 0 := by
    by_cases h : i = j
    · subst i
      simp only [extend, ite_true]
      split <;> omega
    · simp [extend, h]
  simp only [limit, point, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_assoc]

theorem below (j : I) (h : fits v l) (hj : l j < θ) :
    coeff (adjust v l j) (limit l θ (selected v) + 1) = 0 := by
  apply above _ _ θ (fits_adjust v l j h)
  rw [size_adjust, limit_extend, ite_eq_right hj.not_ge]
  omega

theorem raised (j : I) (h : fits v l) (hp : 0 < θ) (hj : θ < l j) :
    coeff (adjust v l j) (limit l θ (selected v) + 1) = coeff v (limit l θ (selected v)) := by
  have a := top _ _ θ (fits_adjust v l j h)
  rw [size_adjust, limit_extend, ite_eq_left hj.le] at a
  rw [a, top v l θ h]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst i
    simp only [adjust, extend, ite_true]
    exact Row.bump_top _ (h j) hp hj
  · simp [adjust, extend, hi]

/-- The contribution of all unselected slots can change only if the
distinguished source is not selected. That case has zero top term. -/
theorem with_spectators (j : I) (h : fits v l) (hp : 0 < θ) (hj : θ < l j)
    (a b : ℤ) (same : (∃ i, (v j).src i + 1 = l j) → a = b) :
    a * coeff (adjust v l j) (limit l θ (selected v) + 1) =
      b * coeff v (limit l θ (selected v)) := by
  rw [raised v l θ j h hp hj]
  by_cases hz : coeff v (limit l θ (selected v)) = 0
  · simp [hz]
  have nz : (v j).top (l j) θ ≠ 0 := by
    rw [top v l θ h] at hz
    exact fun z => hz (prod_eq_zero (mem_univ j) z)
  rw [Row.top_eq _ (h j) hp hj] at nz
  have test : (v j).size = 1 ∧ ∀ i, (v j).src i + 1 = l j ∧ (v j).tgt i = 0 := by
    by_contra hn
    exact nz (ite_eq_right hn)
  let i : Fin (v j).size := ⟨0, by omega⟩
  rw [same ⟨i, (test.2 i).1⟩]


/-- The two-term transfer at the preceding current degree, coefficient by
coefficient. The source lists use the common order after the transposition.
The input size of the selected tensor positions equals the cut size. -/
theorem consecutive (j b : I) (h : fits v l) (hp : 0 < θ)
    (hj : θ < l j) (hb : l b < θ) (s : Finset I) (hk : s.card = selected v)
    (high : ∀ i ∈ s, θ ≤ l i) (low : ∀ i ∉ s, l i ≤ θ)
    (old first second : ℤ)
    (same : (∃ i, (v j).src i + 1 = l j) → first = old) :
    let m := ∑ i ∈ s, l i
    second * coeff (adjust v l b) (m+1) - first * coeff (adjust v l j) (m+1) =
      -(old * coeff v m) := by
  have eq := partial_eq l θ s high low
  rw [hk] at eq
  dsimp only
  rw [← eq, below v l θ b h hb, with_spectators v l θ j h hp hj first old same]
  simp

end Cut

end TruncatedFlags

end
end CommutingLifts
