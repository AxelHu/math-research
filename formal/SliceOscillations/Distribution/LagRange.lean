import SliceOscillations.Distribution.Rigidity
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue

/-! The closure of the sampled covariances is an interval crossing
zero. Every neighbourhood of every point of the interval is visited
with bounded gaps. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.LagRange

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Correlation Syndetic

theorem often {r : ℝ} (h : r ∈ range cov) {δ : ℝ} (p : 0 < δ) :
    BoundedGaps (fun n => |lag n - r| < δ) := by
  obtain ⟨z,rfl⟩ := h
  exact visits (U := {x | |cov x - cov z| < δ})
    (isOpen_lt (Correlation.continuous.sub continuous_const).abs continuous_const)
    ⟨z,by simpa using p⟩

theorem closure_lag : closure (range lag) = range cov := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ h => by obtain ⟨n,rfl⟩ := h; exact ⟨n • Rotation.shift,rfl⟩)
      (isCompact_range Correlation.continuous).isClosed
  intro r h
  refine Metric.mem_closure_iff.mpr (fun δ p => ?_)
  obtain ⟨_,u⟩ := often h p
  obtain ⟨n,_,_,a⟩ := u 0
  exact ⟨lag n,mem_range_self n,by rwa [dist_comm,Real.dist_eq]⟩

theorem interval :
    ∃ b : ℝ, - cov 0 ≤ b ∧ b < 0 ∧ range cov = Icc b (cov 0) := by
  obtain ⟨x,_,u⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    Correlation.continuous.continuousOn
  obtain ⟨y,h⟩ := Balance.negative
  have low (z : Torus) : cov x ≤ cov z := u (mem_univ z)
  refine ⟨cov x,(abs_le.mp (Rigidity.bound x)).1,(low y).trans_lt h,
    Set.Subset.antisymm ?_ (intermediate_value_univ x 0 Correlation.continuous)⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨low z,(abs_le.mp (Rigidity.bound z)).2⟩

theorem aperiodic {k : ℕ} (p : 0 < k) : ¬ Function.Periodic lag k := by
  intro h
  have a := h 0
  rw [zero_add,show lag 0 = cov 0 by rw [lag,zero_smul]] at a
  exact (abs_lt.mp (Rigidity.strict p)).2.ne a

end SliceOscillations.Distribution.LagRange
