import SliceOscillations.Spectrum.Parseval

/-! The autocorrelation of a short arc is a localized tent.
Its expansion gives an absolutely summable filter centered at
any prescribed target frequency. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Band

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Parseval
open scoped ComplexConjugate

def arc (r : ℝ) : Torus → ℂ := (ball 0 (r/2)).indicator (fun _ => 1)

theorem square (r : ℝ) : MemLp (arc r) 2 Residual.haar :=
  memLp_indicator_const _ measurableSet_ball _ (Or.inr (measure_ne_top _ _))

theorem at_zero {r : ℝ} (p : 0 < r) : corr (arc r) 0 ≠ 0 := by
  have eq (x : Torus) : conj (arc r x) * arc r (x+0) = arc r x := by
    rw [add_zero]
    by_cases h : x ∈ ball (0:Torus) (r/2)
    · simp [arc,h]
    simp [arc,h]
  have b : 0 < Residual.haar (ball (0:Torus) (r/2)) :=
    isOpen_ball.measure_pos _ ⟨_,mem_ball_self (half_pos p)⟩
  unfold corr
  simp_rw [eq]
  rw [arc,integral_indicator_const _ measurableSet_ball]
  exact smul_ne_zero (ENNReal.toReal_pos b.ne' (measure_ne_top _ _)).ne' one_ne_zero

theorem outside {x z : Torus} {r : ℝ} (h : x ∉ ball z r) :
    corr (arc r) (x-z) = 0 := by
  have d (t : Torus) : dist (t+(x-z)) t = dist x z := by
    calc
      _ = dist (t+(x-z)) (t+0) := by rw [add_zero]
      _ = dist (x-z) 0 := dist_add_left _ _ _
      _ = dist x z := by
        simpa using (dist_add_right (x-z) (0:Torus) z).symm
  unfold corr
  have eq (t : Torus) : conj (arc r t) * arc r (t+(x-z)) = 0 := by
    by_cases u : t ∈ ball (0:Torus) (r/2)
    · have v : t + (x-z) ∉ ball (0:Torus) (r/2) := by
        intro b
        apply h
        rw [mem_ball,← d t]
        exact (dist_triangle _ 0 _).trans_lt (by
          rw [dist_comm (0:Torus) t]
          linarith [mem_ball.mp u,mem_ball.mp b])
      simp [arc,v]
    simp [arc,u]
  simp only [eq,integral_zero]

def filterAt (z : Torus) (r : ℝ) (i : ℤ) :=
  weights (arc r) i * fourier i (-z)

theorem sum (z : Torus) (r : ℝ) : Summable (fun i => ‖filterAt z r i‖) := by
  simp only [filterAt,norm_mul,Multiplier.unit,mul_one]
  exact Parseval.summable (square r)

theorem expansion (x z : Torus) (r : ℝ) :
    (∑' i, filterAt z r i * fourier i x) = corr (arc r) (x-z) := by
  rw [← (Parseval.expansion (square r) (x-z)).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [filterAt,sub_eq_add_neg,add_comm x,Multiplier.char,mul_assoc]

end SliceOscillations.Spectrum.Band
