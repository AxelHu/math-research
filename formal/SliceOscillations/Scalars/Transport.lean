import SliceOscillations.Scalars.Residual
import SliceOscillations.Scalars.Prefix
import SliceOscillations.Scalars.Densities

/-! The Jacobian converts the cloud transition into an averaging inequality
for the densities, valid outside a Lebesgue null set for each pair of times. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Transport

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Densities Prefix Residual

variable {η ν : Measure ℝ} [IsFiniteMeasure η] [IsFiniteMeasure ν]

theorem finite_candidates (v : Circle) (k : ℕ) (A : Set ℝ) :
    candidates v k η A ≠ ∞ := by
  rw [candidates,Measure.smul_apply,smul_eq_mul,weight,Measure.finset_sum_apply]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr (fun w _ => measure_ne_top _ _))

theorem evaluate (v : Circle) (k : ℕ) {A : Set ℝ} (m : MeasurableSet A) :
    (candidates v k η).real A =
      (125/169:ℝ)^k * ∑ w : Word k, η.real (Branches.inverse v w ⁻¹' A) := by
  rw [Measure.real,candidates,Measure.smul_apply,smul_eq_mul,weight,Measure.finset_sum_apply,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun w _ => measure_ne_top _ _)]
  simp only [Measure.real,Measure.map_apply (continuous_inverse _ _).measurable m]

theorem average (v : Circle) (k : ℕ) (h : η ≤ volume) {A : Set ℝ} (m : MeasurableSet A) :
    ∫ z in A, avg v k (value η) z = (candidates v k η).real A := by
  simp only [avg]
  rw [integral_const_mul,integral_finset_sum _ fun w _ =>
    (Prefix.integrable v w (Densities.integrable h)).integrableOn,evaluate _ _ m]
  simp_rw [Prefix.substitution _ _ (Densities.measurable η) m,on_set h]
  rw [← Finset.mul_sum,← mul_assoc]
  congr 1
  rw [probability,GPWords.scale,div_pow,div_eq_mul_inv,mul_comm]

theorem chain (v : Circle) (k : ℕ) (h : η ≤ volume) (g : ν ≤ volume)
    (e : ν ≤ candidates v k η) :
    value ν ≤ᵐ[volume] avg v k (value η) := by
  refine ae_le_of_forall_setIntegral_le (Densities.integrable g)
    (maps _ _ (Densities.integrable h)) fun A m _ => ?_
  rw [on_set g,average _ _ h m]
  exact ENNReal.toReal_mono (finite_candidates _ _ _) (e A)

theorem lifted {p : Paths.Tracks.Space} {α : ℕ → Measure ℝ} (h : Lift p α) (i k : ℕ) :
    value (α (i+k)) ≤ᵐ[volume] avg (direction p.1 i) k (value (α i)) := by
  letI := h.finite i
  letI := h.finite (i+k)
  exact chain _ _ (h.bound _) (h.bound _) (h.chain _ _)

end SliceOscillations.Scalars.Transport
