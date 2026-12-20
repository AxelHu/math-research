import SliceOscillations.Scalars.Weak
import SliceOscillations.Paths

/-! One atom for each occupied prefix. Phase and residual offset are
kept together to make the last-word maps continuous. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Atoms

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Affine Transfer.Graph Averages.Offsets Distribution.CountLaw

def pointMass (z : Space) : FiniteMeasure Space := ⟨Measure.dirac z,by infer_instance⟩

def cost (z : Space) (n : ℕ) := (125/169:ℝ)^n / density (e z.1) z.2

def cloud (z : Space) (n : ℕ) : FiniteMeasure Space :=
  (cost z n).toNNReal • ∑ w ∈ hit (e z.1) z.2 univ n, pointMass (takeWord w z)

theorem nonnegative (z : Space) (n : ℕ) : 0 ≤ cost z n := by
  unfold cost density
  positivity

theorem formula (z : Space) (n : ℕ) (A : Set Space) :
    (cloud z n : Measure Space) A =
    ENNReal.ofReal (cost z n) * ∑ w ∈ hit (e z.1) z.2 univ n, dirac (takeWord w z) A := by
  simp only [cloud,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum,
    Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Measure.finset_sum_apply]
  rfl

theorem total (z : Space) (n : ℕ) :
    (cloud z n : Measure Space) univ = ENNReal.ofReal (sample (e z.1) z.2 n) := by
  rw [formula]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (nonnegative z n)]
  unfold cost sample B GPBranchCount.count
  rw [div_mul_eq_mul_div]

theorem mass (z : Space) (n : ℕ) :
    ((cloud z n).mass : ℝ) = sample (e z.1) z.2 n := by
  have eq := congrArg ENNReal.toReal (total z n)
  rw [← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,ENNReal.toReal_ofReal] at eq
  · exact eq
  unfold sample B density
  positivity

theorem vanishes (z : Space) (n : ℕ) (A : Set Space)
    (h : ∀ w ∈ hit (e z.1) z.2 univ n, takeWord w z ∉ A) :
    (cloud z n : Measure Space) A = 0 := by
  rw [formula,Finset.sum_eq_zero (fun w hw => by
    simp [Measure.dirac_apply,Set.indicator_of_notMem (h w hw)]),mul_zero]

theorem support (z : Space) (n : ℕ) : cloud z n graphᶜ = 0 := by
  rw [FiniteMeasure.null_iff_toMeasure_null]
  exact vanishes _ _ _ fun w hw => not_not.mpr ((membership z w).mp hw)

theorem select {z : Space} (h : Visits.LocalControl.Admissible (e z.1) z.2)
    (s : ℕ → ℕ) : ∃ μ : FiniteMeasure Space, μ graphᶜ = 0 ∧
      Tendsto (fun j => cloud z (s j)) Weak.along (𝓝 μ) := by
  obtain ⟨C,u,_⟩ := bounded h.1 h.2
  refine Weak.limit Transfer.Graph.compact C.toNNReal _ fun j => ⟨?_,support _ _⟩
  rw [← NNReal.coe_le_coe,mass]
  exact (u (s j)).2.trans (Real.le_coe_toNNReal C)

end SliceOscillations.Scalars.Atoms
