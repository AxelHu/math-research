module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Summing the layers without inverting the affine-line class
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Blowdown

open Finset

variable {R ι : Type*} [CommRing R]

/-- The projective count, with the affine space of choices of the lift. -/
def lines (L : R) (a j l : ℕ) : R :=
  L^a * ∑ i ∈ range (max j l - a), L^i

theorem layer (L : R) {a j : ℕ} (le : a ≤ j) (l : ℕ) :
    lines L a j (l+1) - lines L a j l = if j ≤ l then L^l else 0 := by
  by_cases h : j ≤ l
  · have e : l + 1 - a = l - a + 1 := by omega
    have f : a + (l - a) = l := by omega
    rw [ite_eq_left h, lines, lines, max_eq_right h,
      max_eq_right (show j ≤ l+1 by omega), e, sum_range_succ,
      mul_add, add_sub_cancel_left, ← pow_add, f]
  · rw [ite_eq_right h, lines, lines, max_eq_left (show l+1 ≤ j by omega),
      max_eq_left (show l ≤ j by omega), sub_self]

lemma powers (Y : R) (j d : ℕ) :
    (Y - 1) * (∑ i ∈ range d, if j ≤ i then Y^i else 0) =
      Y^d - Y^(min j d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases h : j ≤ d
    · rw [ite_eq_left h, min_eq_left h, min_eq_left (show j ≤ d+1 by omega), pow_succ]
      ring
    · rw [ite_eq_right h, min_eq_right (show d ≤ j by omega),
        min_eq_right (show d+1 ≤ j by omega)]
      ring

/-- Retain both variables, without assuming s or L is invertible. -/
theorem marked_sum (s L : R) {a j d : ℕ} (le : a ≤ j) (jd : j ≤ d) :
    (s*L - 1) * (∑ i ∈ range d, s^i * (lines L a j (i+1) - lines L a j i)) =
      (s*L)^d - (s*L)^j := by
  have e := powers (s*L) j d
  rw [min_eq_left jd] at e
  rw [← e]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [layer L le]
  split <;> simp [mul_pow]

/-- Sum the line count over a finite family of strata with arbitrary weights. -/
def outgoingSum (F : Finset ι) (a j : ι → ℕ) (weight : ι → R) (L : R) (l : ℕ) : R :=
  ∑ x ∈ F, weight x * lines L (a x) (j x) l

def markedSum (F : Finset ι) (j : ι → ℕ) (weight : ι → R) (Y : R) : R :=
  ∑ x ∈ F, weight x * Y^(j x)

theorem all_strata (F : Finset ι) (a j : ι → ℕ) (weight : ι → R) (s L : R) (d : ℕ)
    (bounds : ∀ x ∈ F, a x ≤ j x ∧ j x ≤ d) :
    let J := outgoingSum F a j weight L
    (s*L - 1) * (∑ i ∈ range d, s^i * (J (i+1) - J i)) =
      (s*L)^d * (∑ x ∈ F, weight x) - markedSum F j weight (s*L) := by
  dsimp only [outgoingSum, markedSum]
  simp_rw [mul_sum, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x h
  have eq := marked_sum s L (bounds x h).1 (bounds x h).2
  calc
    _ = weight x * ((s*L-1) *
        ∑ i ∈ range d, s^i * (lines L (a x) (j x) (i+1) - lines L (a x) (j x) i)) := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [eq]; ring

/-- The boundary series is measured in a fixed largest ambient lattice.
Each move to a smaller level recovers one power of the length variable. -/
theorem unwind (s r : R) (B J : ℕ → R) (d : ℕ) (initial : B 0 = 0)
    (step : ∀ i < d, s * B (i+1) = B i + r * (J (i+1) - J i)) :
    s^d * B d = r * ∑ i ∈ range d, s^i * (J (i+1) - J i) := by
  induction d with
  | zero => simp [initial]
  | succ d ih =>
    rw [pow_succ, mul_assoc, step d d.lt_succ_self, mul_add,
      ih (fun i h => step i (by omega)), sum_range_succ]
    ring

theorem collect (s r T : R) (B J : ℕ → R) (k : ℕ) (initial : B 0 = 0)
    (step : ∀ i < k, s * B (i+1) = B i + r * (J (i+1) - J i))
    (top : T = B k + r * (J (k+1) - J k)) :
    s^k * T = r * ∑ i ∈ range (k+1), s^i * (J (i+1) - J i) := by
  rw [top, mul_add, unwind s r B J k initial step, sum_range_succ]
  ring

/-- Cleared blowdown formula for the ideal column, including the boundary.
Here d=k+1, the old lengths carry s^(d choose 2), and T already includes
the subtraction of the shifted pair sum. -/
theorem ideal_formula (F : Finset ι) (a j : ι → ℕ) (weight : ι → R)
    (s L T : R) (B : ℕ → R) (k : ℕ)
    (bounds : ∀ x ∈ F, a x ≤ j x ∧ j x ≤ k+1)
    (initial : B 0 = 0)
    (step : ∀ i < k, s * B (i+1) = B i + s^((k+1).choose 2) *
      (outgoingSum F a j weight L (i+1) - outgoingSum F a j weight L i))
    (top : T = B k + s^((k+1).choose 2) *
      (outgoingSum F a j weight L (k+1) - outgoingSum F a j weight L k)) :
    s^k * ((s*L-1) * T) =
    s^k * (s^(k.choose 2) *
      ((s*L)^(k+1) * (∑ x ∈ F, weight x) - markedSum F j weight (s*L))) := by
  have e := all_strata F a j weight s L (k+1) bounds
  dsimp only at e
  rw [mul_left_comm, collect s _ T B (outgoingSum F a j weight L) k initial step top,
    mul_left_comm, e, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_assoc]

/-- Normalization case, where there is no boundary series. -/
theorem normalization_formula (F : Finset ι) (a j : ι → ℕ) (weight : ι → R)
    (L : R) (d : ℕ) (bounds : ∀ x ∈ F, a x ≤ j x ∧ j x ≤ d) :
    (L-1) * (outgoingSum F a j weight L d - outgoingSum F a j weight L 0) =
    L^d * (∑ x ∈ F, weight x) - markedSum F j weight L := by
  have e := all_strata F a j weight 1 L d bounds
  simp only [one_pow, one_mul] at e
  rw [sum_range_sub] at e
  exact e

end Blowdown

end
end CommutingLifts
