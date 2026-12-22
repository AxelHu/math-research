import CutOverlaps.QuotientLine
import CutOverlaps.QuotientInsert

/-! Finite directional readings with inverse constant two in every
dimension, including dimension zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

variable {K : Type*} [Fintype K]

def detects (T : Finset (Axis K)) :=
  ∀ x : Space K, ∀ t : ℝ, 0 ≤ t →
    (∀ a ∈ T, |⟪a.val,x⟫| ≤ t) → ‖x‖ ≤ 2*t

theorem finite_directions (K : Type*) [Fintype K] :
    ∃ T : Finset (Axis K), detects T := by
  let U (a : Axis K) := {x : Space K | 1/2 < |⟪a.val,x⟫|}
  have op (a : Axis K) : IsOpen (U a) :=
    isOpen_lt continuous_const (by fun_prop)
  have cover : Metric.sphere (0 : Space K) 1 ⊆ ⋃ a, U a := by
    intro x hx
    have h : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,h⟩,?_⟩
    change (1:ℝ)/2 < |⟪x,x⟫|
    rw [real_inner_self_eq_norm_sq,h]
    norm_num
  obtain ⟨T,hit⟩ := (isCompact_sphere _ _).elim_finite_subcover U op cover
  refine ⟨T,?_⟩
  intro x t nn bound
  by_cases zero : x = 0
  · rw [zero,norm_zero]
    exact mul_nonneg zero_le_two nn
  have pos := norm_pos_iff.mpr zero
  have u : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space K) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
      inv_mul_cancel₀ pos.ne']
  obtain ⟨a,ha,large⟩ := mem_iUnion₂.mp (hit u)
  change (1:ℝ)/2 < |⟪a.val,‖x‖⁻¹ • x⟫| at large
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr pos),
    lt_inv_mul_iff₀ pos] at large
  linarith only [large,bound a ha]

end CutOverlaps.Dictionary.MetricCode
