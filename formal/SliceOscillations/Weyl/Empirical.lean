import SliceOscillations.Weyl.Windows

/-! Equal mass at each step, including repetitions. The zero-length
expression is only an auxiliary convention. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Empirical

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Windows

def atom (p : Space) : FiniteMeasure Space := ⟨Measure.dirac p,by infer_instance⟩

def sample (p : Space) (s n : ℕ) : FiniteMeasure Space :=
  (n:ℝ≥0)⁻¹ • ∑ j ∈ Finset.range n, atom (move (j+s) p)

theorem formula (p : Space) (s n : ℕ) (A : Set Space) :
    (sample p s n : Measure Space) A =
      ((↑((n:ℝ≥0)⁻¹)):ℝ≥0∞) * ∑ j ∈ Finset.range n, dirac (move (j+s) p) A := by
  simp only [sample,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum,
    Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Measure.finset_sum_apply]
  rfl

theorem mass (p : Space) (s n : ℕ) : (sample p s n).mass = (n:ℝ≥0)⁻¹ * n := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,formula]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,ENNReal.coe_mul,ENNReal.coe_natCast]

theorem total (p : Space) (s : ℕ) {n : ℕ} (h : 0 < n) :
    (sample p s n : Measure Space) univ = 1 := by
  rw [← FiniteMeasure.ennreal_mass,mass,inv_mul_cancel₀ (by positivity),ENNReal.coe_one]

theorem upper (p : Space) (s n : ℕ) : (sample p s n).mass ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [mass]
  rw [mass,inv_mul_cancel₀ (by positivity)]

theorem support (p : Space) (s n : ℕ) : sample p s n (orbit p)ᶜ = 0 := by
  rw [FiniteMeasure.null_iff_toMeasure_null,formula]
  rw [Finset.sum_eq_zero (fun j _ => by
    simp [Measure.dirac_apply,visit]),mul_zero]

theorem read (p : Space) (F : Space → ℝ) (s n : ℕ) :
    (∫ q, F q ∂(sample p s n : Measure Space)) = mean p F s n := by
  simp only [sample,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum]
  rw [integral_smul_nnreal_measure,integral_finset_sum_measure (μ := fun j => (atom (move (j+s) p) : Measure Space)) (f := F) (fun _ _ => integrable_dirac (by simp))]
  rw [NNReal.smul_def,NNReal.coe_inv,NNReal.coe_natCast,smul_eq_mul]
  change _ * ∑ j ∈ Finset.range n, ∫ a, F a ∂dirac (move (j+s) p) = _
  simp only [integral_dirac]
  rfl

end SliceOscillations.Weyl.Empirical
