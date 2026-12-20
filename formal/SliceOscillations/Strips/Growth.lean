import SliceOscillations.Strips.Transition

/-! Telescoping the weighted recursion. Both the base level and the depth of the refinement are arbitrary. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Growth

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Weights

theorem weighted (v : Circle) (y : ℝ) (n k : ℕ) :
    count v y univ (n+k)^6 * D (v * spin n) ≤
      count v y univ n^6 * 36400^k * D (v * spin (n+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := lt_of_lt_of_le (by decide : 0 < 54880000) (Weights.range (v * spin (n+k))).1
    refine Nat.le_of_mul_le_mul_right ?_ p
    calc
      _ = count v y univ (n+k+1)^6 * D (v * spin (n+k)) * D (v * spin n) := by
        rw [mul_right_comm,← Nat.add_assoc n k]
      _ ≤ count v y univ (n+k)^6 * 36400 * D (v * spin (n+k+1)) * D (v * spin n) :=
        Nat.mul_le_mul_right _ (Transition.lift v y (n+k))
      _ = count v y univ (n+k)^6 * D (v * spin n) *
          (36400 * D (v * spin (n+k+1))) := by ring
      _ ≤ count v y univ n^6 * 36400^k * D (v * spin (n+k)) *
          (36400 * D (v * spin (n+k+1))) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← Nat.add_assoc n k,pow_succ]; ring

theorem sixth (v : Circle) (y : ℝ) (n k : ℕ) :
    count v y univ (n+k+1)^6 ≤ (13 * count v y univ n)^6 * 36400^k := by
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < 54880000)
  calc
    _ ≤ count v y univ (n+k+1)^6 * D (v * spin n) :=
      Nat.mul_le_mul_left _ (Weights.range _).1
    _ ≤ count v y univ n^6 * 36400^(k+1) * D (v * spin (n+k+1)) :=
      weighted v y n (k+1)
    _ ≤ count v y univ n^6 * 36400^(k+1) * 7277342800 :=
      Nat.mul_le_mul_left _ (Weights.range _).2
    _ = _ := by rw [pow_succ];ring

theorem simple (v : Circle) (y : ℝ) (n k : ℕ) :
    count v y univ (n+k+1) ≤ 13 * count v y univ n * 6^k := by
  refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ (0:ℕ)) (Nat.zero_le _) ?_
  rw [mul_pow _ (6^k),← pow_mul,mul_comm k 6,pow_mul]
  exact (sixth v y n k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k))

theorem lower (v : Circle) (y : ℝ) (n k : ℕ) :
    count v y univ n ≤ count v y univ (n+k) :=
  monotone_nat_of_le_succ (Children.monotone v y) (Nat.le_add_right _ _)

theorem zero (v : Circle) (y : ℝ) : count v y univ 0 ≤ 1 := by
  have t := Finset.card_le_univ (hit v y univ 0)
  exact t.trans_eq Fintype.card_unique

end SliceOscillations.Strips.Growth
