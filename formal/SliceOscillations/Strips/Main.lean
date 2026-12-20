import SliceOscillations.Strips.Sharp
import SliceOscillations.Strips.Cover
import SliceOscillations.Strips.Lengths
import SliceOscillations.Strips.Fibres

/-! Uniform local growth, dimension, covers and limiting records for Gaussian slices. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem local_two (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    count v y U (n+2) ≤ count v y U n * 52 := by
  have h (u : Circle) (z : ℝ) : (count u z univ 2:ℝ) ≤ 52 := by
    have t := (TwoSteps.count_two u z 0).trans (Nat.mul_le_mul_right 52 (Growth.zero u z))
    exact_mod_cast show count u z univ 2 ≤ 52 from t
  exact_mod_cast Local.lift v y U n 2 h

theorem local_rate (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k+1):ℝ) ≤ 13 * count v y U n * Rate.base^k := by
  rw [Nat.add_assoc]
  refine (Local.upper v y U n (k+1)).trans_eq ?_
  have p := Rate.pos
  rw [pow_succ]
  field_simp

theorem local_sixth (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k+1)^6 ≤ (13 * count v y U n)^6 * 36400^k := by
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) (local_rate v y U n k) 6
  rw [mul_pow _ (Rate.base^k),← pow_mul,mul_comm k 6,pow_mul,Rate.sixth] at t
  exact_mod_cast t

theorem local_one (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    count v y U (n+1) ≤ 13 * count v y U n := by
  have t := local_rate v y U n 0
  rw [pow_zero,mul_one] at t
  exact_mod_cast t

theorem sharp :
    ∃ y : ℝ, count 1 y univ 0 = 1 ∧ count 1 y univ 1 = 13 := by
  obtain ⟨y,h⟩ := Sharp.attained
  have t := Growth.zero 1 y
  have b := local_one 1 y univ 0
  rw [zero_add,h] at b
  have a : 1 ≤ count 1 y univ 0 := by omega
  exact ⟨y,le_antisymm t a,h⟩

theorem angular (v : Circle) :
    (∀ n, volume.real (N (v * spin n)) = 0) ∨
    ∀ n, 0 < volume.real (N (v * spin n)) := by
  rcases Records.split (Lengths.all v) with h|h
  · exact Or.inl fun n => congrFun h n
  exact Or.inr h

theorem hull (x : Torus) (y : ℝ) (p : Paths.Tracks.Space) (m : p ∈ Paths.Order.actual x y) :
    p.2 = 0 ∨ ∀ n, 0 < p.2 n := Records.split (Records.actual m)

end SliceOscillations.Strips.Main
