import SemigroupLimits.Crossing
import Mathlib.Data.Nat.Choose.Basic

/-!
# Comparing the Wick pairing expression to one crossing probability

The combinatorial input is the number of pairings with a given count of
internal pairs. Here we check its factorial simplification and compare
the entire expression, with an explicit additive remainder.
-/

namespace SemigroupLimits

noncomputable section
open Finset

def pairCount (a b l : ℕ) : ℕ :=
  (a.choose l * b.choose l * l.factorial)^2 * (a-l).factorial * (b-l).factorial

theorem pairCount_eq {a b l : ℕ} (ha : l ≤ a) (hb : l ≤ b) :
    pairCount a b l = a.factorial * b.factorial * a.choose l * b.choose l := by
  calc
    _ = (a.choose l * l.factorial * (a-l).factorial) *
         (b.choose l * l.factorial * (b-l).factorial) * a.choose l * b.choose l := by
      unfold pairCount
      ring
    _ = _ := by
      rw [Nat.choose_mul_factorial_mul_factorial ha, Nat.choose_mul_factorial_mul_factorial hb]

namespace RowLaw

variable {A : Type*} [Fintype A] (p : RowLaw A) (k : A → ℝ)

theorem crossing_nonneg (a b : ℕ) (B : ℝ) : 0 ≤ p.crossing k a b B := by
  unfold crossing
  calc
    0 = p.draws k a (fun _ => p.draws k b (fun _ => 0)) := by
      rw [draws_const, draws_const]
    _ ≤ _ := by
      apply p.draws_mono
      intro x
      apply p.draws_mono
      intro y
      unfold outside
      split <;> norm_num

def pairMass (a b : ℕ) (B : ℝ) : ℝ :=
  ∑ l ∈ range (min a b + 1),
    pairCount a b l * p.crossing k (a-l) (b-l) B

def pairFactor (a b : ℕ) : ℝ :=
  ∑ l ∈ range (min a b + 1), (pairCount a b l : ℝ)

theorem pairMass_lower (a b : ℕ) (B : ℝ) :
    (a.factorial : ℝ) * b.factorial * p.crossing k a b B ≤ p.pairMass k a b B := by
  have h := single_le_sum (s := range (min a b + 1))
    (f := fun l => (pairCount a b l : ℝ) * p.crossing k (a-l) (b-l) B)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (p.crossing_nonneg k _ _ _))
    (mem_range.mpr (Nat.succ_pos _))
  dsimp only at h
  rw [pairCount_eq (Nat.zero_le a) (Nat.zero_le b)] at h
  simpa [pairMass] using h

theorem pairMass_upper (a b : ℕ) (B : ℝ) :
    p.pairMass k a b B ≤ pairFactor a b * (2 * p.crossing k a b B) := by
  rw [pairFactor, pairMass, sum_mul]
  apply sum_le_sum
  intro l hl
  obtain ⟨ha, hb⟩ := Nat.le_min.mp (Nat.le_of_lt_succ (mem_range.mp hl))
  have h := p.crossing_smaller k (a-l) (b-l) l B
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem pairMass_with_error (a b : ℕ) (B x E : ℝ)
    (h : |x - p.pairMass k a b B| ≤ E) :
    (a.factorial : ℝ) * b.factorial * p.crossing k a b B - E ≤ x ∧
    x ≤ pairFactor a b * (2 * p.crossing k a b B) + E := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp h
  constructor
  · linarith [p.pairMass_lower k a b B]
  · linarith [p.pairMass_upper k a b B]

end RowLaw
end
end SemigroupLimits
