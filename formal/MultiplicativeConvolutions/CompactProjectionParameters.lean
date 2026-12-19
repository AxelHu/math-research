import MultiplicativeConvolutions.EuclideanKernelProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Real orthogonal projections can be parametrized directly by a compact
set of operators with fixed ranks, without quotient coordinates on the
Grassmannian. Rank upper bounds are closed in the operator topology. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactProjectionParameters
open Set Module
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def rankN (T : E→L[ℝ]F) : ℕ := finrank ℝ (LinearMap.range T.toLinearMap)

omit [FiniteDimensional ℝ F] in
theorem isClosed_rank_le (d : ℕ) : IsClosed {T : E→L[ℝ]F | rankN T≤d} := by
  have h := (isOpen_setOf_nat_le_rank (𝕜:=ℝ) (E:=E) (F:=F) (d+1)).isClosed_compl
  convert h using 1
  ext T
  change rankN T≤d ↔ ¬((d+1:ℕ):Cardinal)≤Module.rank ℝ (LinearMap.range T.toLinearMap)
  rw [←Module.finrank_eq_rank]
  simp only [Nat.cast_le]
  change rankN T≤d ↔ ¬d+1≤rankN T
  omega

theorem isClosed_star_set : IsClosed {T : E→L[ℝ]E | IsStarProjection T} := by
  simp only [isStarProjection_iff']
  exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter (isClosed_eq continuous_star continuous_id)

def family (d e : ℕ) : Set (E→L[ℝ]E) := {T | IsStarProjection T ∧ rankN T≤d ∧ rankN (1-T)≤e}

theorem compact_family (d e : ℕ) : IsCompact (family (E:=E) d e) := by
  have hC : IsClosed (family (E:=E) d e) := isClosed_star_set.inter
    ((isClosed_rank_le d).inter ((isClosed_rank_le e).preimage (continuous_const.sub continuous_id)))
  apply (isCompact_closedBall (0 : E→L[ℝ]E) 1).of_isClosed_subset hC
  intro T hT
  obtain ⟨U,_,hU⟩ := isStarProjection_iff_eq_starProjection.mp hT.1
  rw [hU,Metric.mem_closedBall,dist_zero_right]
  exact U.starProjection_norm_le

end MultiplicativeConvolutions.CompactProjectionParameters
