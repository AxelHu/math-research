import SliceOscillations.Certified.Exponent

/-! The improved growth carries over to all normalized count records, their late limits and every orbit of projection lengths. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Applications

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Exponent Transfer.Graph Averages.Offsets Paths

def factor (k : ℕ) := min (10 * (Samples.q * lam)^k) (11 * (Samples.q * better)^k)

theorem law (v : Circle) (y : ℝ) (n k : ℕ) :
    B v y (n+k) ≤ Applications.factor k * B v y n := by
  have p : 0 ≤ B v y n := by unfold B;positivity
  rw [Applications.factor,min_mul_of_nonneg _ _ p,B,B,pow_add,Samples.q,mul_pow,mul_pow]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (Exponent.refine v y univ n k)
      (by positivity : (0:ℝ) ≤ (125/169)^n * (125/169)^k)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (strict_refine v y univ n k)
    (by positivity : (0:ℝ) ≤ (125/169)^n * (125/169)^k)).trans_eq ?_
  ring

theorem sample (v : Circle) (y : ℝ) (n k : ℕ) :
    CountLaw.sample v y (n+k) ≤ Applications.factor k * CountLaw.sample v y n := by
  rw [CountLaw.sample,CountLaw.sample,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (law v y n k) ENNReal.toReal_nonneg

theorem actual {x : Torus} {y : ℝ} {p : Tracks.Space} (h : p ∈ Paths.Order.actual x y)
    (n k : ℕ) : p.2 (n+k) ≤ Applications.factor k * p.2 n := by
  obtain ⟨s,_,c⟩ := Limits.extract (x := x) (a := CountLaw.sample (e x) y) h
  have u (i : ℕ) : Tendsto (fun j => CountLaw.sample (e x) y (s j + i)) atTop (𝓝 (p.2 i)) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp c
  apply le_of_tendsto_of_tendsto (u (n+k)) ((u n).const_mul (Applications.factor k))
  exact Eventually.of_forall fun j => by
    simp only [← Nat.add_assoc]
    exact sample _ _ _ _

theorem angular (v : Circle) (n k : ℕ) :
    Angles.len (v * spin (n+k)) ≤ Applications.factor k * Angles.len (v * spin n) := by
  have u := Exponent.positive
  have b := Exponent.pos
  exact Lengths.integral v (by unfold Applications.factor Samples.q; positivity)
    (fun y => law v y n k)

end SliceOscillations.Certified.Applications
