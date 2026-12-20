import FiniteHeightDeficit.Chain

/-!
Adding the positive parts of adjacent changes gives the upper envelope
when the crossings are ordered. We verify this identity for all the
q-circle lines in the prescribed crossing construction.
-/

noncomputable section
namespace FiniteHeightDeficit
open Finset TwoIndicators

variable {q p x y : ℝ} {t : ℕ → ℝ} {n : ℕ}

def crossingSum (q : ℝ) (t : ℕ → ℝ) (n : ℕ) (x y : ℝ) :=
  line q t 0 x y + ∑ j ∈ range n,
    (vertical q (t (j+1)) - vertical q (t j)) *
      max (y - knot q (t j) (t (j+1)) * x) 0

theorem add_step (hq : 1 < q) (ht : ∀ j, 0 < t j) (hi : StrictMono t)
    (n : ℕ) (x y : ℝ) :
    crossingSum q t (n+1) x y =
      crossingSum q t n x y + max (line q t (n+1) x y - line q t n x y) 0 := by
  have h := vertical_increasing hq (ht n) (hi (Nat.lt_succ_self n))
  rw [crossingSum, sum_range_succ, crossingSum, line_step, add_assoc]
  by_cases hy : 0 ≤ y - knot q (t n) (t (n+1)) * x
  · rw [max_eq_left hy,max_eq_left (mul_nonneg h.le hy)]
  · rw [max_eq_right (le_of_not_ge hy),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_ge hy)),mul_zero]

theorem reached_last (hq : 1 < q) (ht : ∀ j, 0 < t j) (hi : StrictMono t)
    (hx : 0 ≤ x) (hy : knot q (t n) (t (n+1)) * x ≤ y) :
    crossingSum q t n x y = line q t n x y := by
  induction n with
  | zero => simp [crossingSum]
  | succ n ih =>
    have hknots := increasing_knots hq ht hi (Nat.lt_succ_self n)
    have hle := (mul_le_mul_of_nonneg_right hknots.le hx).trans hy
    have hstep : 0 ≤ line q t (n+1) x y - line q t n x y := by
      rw [line_step]
      exact mul_nonneg (vertical_increasing hq (ht n) (hi (Nat.lt_succ_self n))).le
        (sub_nonneg.mpr hle)
    rw [add_step hq ht hi,ih hle,max_eq_left hstep]
    ring

theorem envelope_realized (hq : 1 < q) (ht : ∀ j, 0 < t j) (hi : StrictMono t)
    (hx : 0 ≤ x) (n : ℕ) (y : ℝ) :
    ∃ j ≤ n, crossingSum q t n x y = line q t j x y := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [crossingSum]⟩
  | succ n ih =>
    rw [add_step hq ht hi]
    have h := (vertical_increasing hq (ht n) (hi (Nat.lt_succ_self n))).le
    rcases le_total y (knot q (t n) (t (n+1)) * x) with hy|hy
    · obtain ⟨j,hj,hj'⟩ := ih
      refine ⟨j,hj.trans (Nat.le_succ n),?_⟩
      rw [line_step,max_eq_right (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hy)),
        add_zero,hj']
    · refine ⟨n+1,le_rfl,?_⟩
      have hh : 0 ≤ line q t (n+1) x y - line q t n x y := by
        rw [line_step]
        exact mul_nonneg h (sub_nonneg.mpr hy)
      rw [max_eq_left hh,reached_last hq ht hi hx hy]
      ring

theorem crossing_bound (hpq : p.HolderConjugate q) (ht : ∀ j, 0 < t j)
    (hi : StrictMono t) (hn : t n ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    crossingSum q t n x y ≤ gauge p x y := by
  obtain ⟨j,hj,h⟩ := envelope_realized hpq.symm.lt ht hi hx n y
  rw [h]
  exact (line_bound hpq ht hi ((hi.monotone hj).trans hn) hx hy).2

theorem atomic_sum (q : ℝ) (t : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    crossingSum q t n x y =
      intercept q t n * x + vertical q (t 0) * y + ∑ j ∈ range n,
        (vertical q (t (j+1)) - vertical q (t j)) *
          max (knot q (t j) (t (j+1)) * x) y := by
  induction n with
  | zero => simp [crossingSum,line]
  | succ n ih =>
    rw [crossingSum,sum_range_succ,← add_assoc]
    unfold crossingSum at ih
    rw [ih,sum_range_succ,intercept]
    rcases le_total y (knot q (t n) (t (n+1)) * x) with h|h
    · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring

end FiniteHeightDeficit
