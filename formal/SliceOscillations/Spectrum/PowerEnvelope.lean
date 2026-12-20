import SliceOscillations.Spectrum.Annuli

/-! A geometric envelope turns the dyadic obstruction into a
simultaneous lower bound at every phase in infinitely many shrinking annuli. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.PowerEnvelope

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Dyadic PerfectSupport

def scaleAt (r : ℕ) : ℝ := (3*π/4) / 2^r

def ratio (η : ℝ) : ℝ := Real.sqrt ((2:ℝ)⁻¹ ^ η)

def budget (K η : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (2 * K * (3*π/4)^(1+η)) * ratio η ^ r

theorem summable (K : ℝ) {η : ℝ} (p : 0 < η) : Summable (budget K η) := by
  have v : ratio η < 1 := by
    apply Real.sqrt_lt' (by norm_num : (0:ℝ) < 1) |>.mpr
    rw [one_pow]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) p
  exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _) v).mul_left _

theorem square {K : ℝ} (k : 0 ≤ K) (η : ℝ) (r : ℕ) :
    budget K η r ^ 2 = 2 * 2^r * (K * scaleAt r ^ (1+η)) := by
  have v : ((2:ℝ)⁻¹ ^ η)^r = (((2:ℝ)^r) ^ η)⁻¹ := by
    rw [Real.inv_rpow (by norm_num),inv_pow,← Real.rpow_mul_natCast (by norm_num),
      mul_comm η,Real.rpow_natCast_mul (by norm_num)]
  rw [budget,ratio,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm r,
    pow_mul,Real.sq_sqrt (by positivity),v,scaleAt,Real.div_rpow (by positivity) (by positivity : 0 ≤ (2:ℝ)^r),
    Real.rpow_add (by positivity : 0 < (2:ℝ)^r),Real.rpow_one]
  have n : (2:ℝ)^r ≠ 0 := by positivity
  have m : ((2:ℝ)^r)^η ≠ 0 := by positivity
  field_simp

theorem frequent {U : Set Torus} (h : ¬ Summable (amplitudes U))
    {η : ℝ} (p : 0 < η) (K : ℝ) :
    ∃ᶠ r in atTop, ∀ x ∈ window r, K < Loss.drop U x / ‖x‖^(1+η) := by
  let C := max 0 K
  have c : 0 ≤ C := le_max_left _ _
  apply (Annuli.frequent h (summable C p)).mono
  intro r hr x hx
  have q := hr x hx
  rw [square c η] at q
  have v : 0 < ‖x‖ := lt_of_lt_of_le (Dyadic.positive r) hx.1
  apply lt_of_le_of_lt (le_max_right 0 K)
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow v.le hx.2 (by positivity : 0 ≤ 1+η)) c)
    ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * (2:ℝ)^r)).mp q)

end SliceOscillations.Spectrum.PowerEnvelope
