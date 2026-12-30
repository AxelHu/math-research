import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Ring

open MvPolynomial Finset

/-!
# Identification of indeterminates

A polynomial vanishing on many diagonals has the corresponding linear
factors. Only integral operations are needed for divided differences.
-/

noncomputable section
namespace PrimeObstruction

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Set variable i equal to variable j. -/
def merge (i j : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  rename (fun x => if x = i then j else x)

@[simp] theorem merge_X (i j x : σ) :
    merge i j (X x : MvPolynomial σ R) = X (if x = i then j else x) :=
  rename_X _ _

@[simp] theorem merge_C (i j : σ) (a : R) :
    merge i j (C a : MvPolynomial σ R) = C a :=
  rename_C _ _

theorem degree_merge (i j : σ) (f : MvPolynomial σ R) :
    (merge i j f).totalDegree ≤ f.totalDegree :=
  totalDegree_rename_le _ _

theorem merge_dvd (i j : σ) (f : MvPolynomial σ R) :
    X i - X j ∣ f - merge i j f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ihf ihg
  | mul_X f x ih =>
    rw [map_mul]
    have hx : X i - X j ∣ X x - merge i j (X x : MvPolynomial σ R) := by
      by_cases h : x = i
      · simp [h]
      · simp [h]
    rw [show f * X x - merge i j f * merge i j (X x) =
      (f - merge i j f) * X x + merge i j f * (X x - merge i j (X x)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hx _)

theorem merge_eq_zero_iff (i j : σ) (f : MvPolynomial σ R) :
    merge i j f = 0 ↔ X i - X j ∣ f := by
  constructor
  · intro h
    simpa only [h, sub_zero] using merge_dvd i j f
  · rintro ⟨q, rfl⟩
    by_cases h : j = i
    · simp [h]
    · simp [h]

variable [IsDomain R]

omit [DecidableEq σ] in
theorem difference_ne_zero {i j : σ} (h : i ≠ j) :
    (X i - X j : MvPolynomial σ R) ≠ 0 :=
  sub_ne_zero.mpr fun he => h (X_injective he)

omit [DecidableEq σ] in
theorem degree_difference {i j : σ} (h : i ≠ j) :
    (X i - X j : MvPolynomial σ R).totalDegree = 1 := by
  have hu := totalDegree_sub (X i : MvPolynomial σ R) (X j)
  rw [totalDegree_X, totalDegree_X, max_self] at hu
  have hne : (X i - X j : MvPolynomial σ R).totalDegree ≠ 0 := by
    intro hz
    have hc := totalDegree_eq_zero_iff_eq_C.mp hz
    apply difference_ne_zero (R := R) h
    rw [hc]
    simp
  omega

theorem vanish_many {s : Finset σ} {j : σ} (hj : j ∉ s)
    {f : MvPolynomial σ R} (hd : f.totalDegree < s.card)
    (h : ∀ l ∈ s, merge l j f = 0) : f = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp at hd
  | @insert i s hi ih =>
    rw [mem_insert, not_or] at hj
    have hij := Ne.symm hj.1
    obtain ⟨q, rfl⟩ := (merge_eq_zero_iff _ _ f).mp (h i (mem_insert_self _ _))
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    rw [totalDegree_mul_of_isDomain (difference_ne_zero hij) hq,
      degree_difference hij, card_insert_of_notMem hi] at hd
    suffices q = 0 by rw [this, mul_zero]
    apply ih hj.2 (by omega)
    intro l hl
    have hli : i ≠ l := by
      rintro rfl
      exact hi hl
    have hlj : j ≠ l := by
      rintro rfl
      exact hj.2 hl
    have hz := h l (mem_insert_of_mem hl)
    rw [map_mul, map_sub, merge_X, merge_X, if_neg hli, if_neg hlj] at hz
    exact (mul_eq_zero.mp hz).resolve_left (difference_ne_zero hij)

end PrimeObstruction
