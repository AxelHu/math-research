import SliceOscillations.Scalars.Truncation
import SliceOscillations.Scalars.Mixing

/-! Comparison with projection length. A common scalar works at every
time, with the truncation error determined by the angle alone. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Approximation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distance Densities Residual Distribution Paths.Tracks

theorem absolute {a b : ℝ} (h : a ∈ Icc (0:ℝ) 1) (m : b ∈ Icc (0:ℝ) 1) :
    |a-b| ∈ Icc (0:ℝ) 1 :=
  ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [h.1,m.2],by linarith [h.2,m.1]⟩⟩

theorem compare {p : Space} {η : ℕ → Measure ℝ} (h : Lift p η)
    (a : Mixing.typical p.1) {c : ℝ} (b : c ∈ Icc (0:ℝ) 1) (j n : ℕ) :
    |p.2 n - c * Angles.phase (turn n p.1)| ≤
      j * d (direction p.1 n) (value (η n)) (flat c) + Kernels.tail j (turn n p.1) := by
  let x := turn n p.1
  let g := value (η n)
  have m : Measurable (fun z => |g z - c|) :=
    ((Densities.measurable _).sub measurable_const).abs
  have u := Truncation.error x j (a n).2.1 m (fun z => absolute (bounds _ _) b)
  have k : (∫ z, g z ∂Kernels.length x) = p.2 n := by
    letI := h.finite n
    exact (Densities.on_support (h.bound n) (h.inside n)).trans (h.mass n)
  have l : (∫ _ : ℝ, c ∂Kernels.length x) = c * Angles.phase x := by
    rw [integral_const,smul_eq_mul,mul_comm,Kernels.length_apply,
      Measure.real,Measure.restrict_apply_univ]
    rfl
  refine le_trans ?_ u
  change |p.2 n - c * Angles.phase x| ≤ _
  rw [← k,← l,← integral_sub (Densities.finite _ _) (integrable_const _)]
  exact abs_integral_le_integral_abs

theorem determinant {a b u v c r s : ℝ} (x : u ∈ Icc (0:ℝ) 25)
    (y : v ∈ Icc (0:ℝ) 25) (h : |a-c*u| ≤ r) (g : |b-c*v| ≤ s) :
    |a*v-b*u| ≤ 25 * (r+s) := by
  rw [show a*v-b*u = (a-c*u)*v - (b-c*v)*u by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg y.1,abs_of_nonneg x.1]
  have u₁ := mul_le_mul h y.2 y.1 ((abs_nonneg _).trans h)
  have u₂ := mul_le_mul g x.2 x.1 ((abs_nonneg _).trans g)
  linarith

end SliceOscillations.Scalars.Approximation
