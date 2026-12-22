import CutOverlaps.HistorySimFrame
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A proper nonzero subspace of the plane and its orthogonal
complement are each spanned by one unit vector. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

theorem proper_rank (lo : V ≠ ⊥) (hi : V ≠ ⊤) : finrank ℝ V = 1 := by
  have low := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr lo)
  have high := Submodule.finrank_lt hi
  rw [finrank_euclideanSpace,Fintype.card_fin] at high
  have pos : 0 < finrank ℝ V := (Nat.zero_le _).trans_lt low
  omega

theorem rank_perp (rank : finrank ℝ V = 1) : finrank ℝ Vᗮ = 1 := by
  have sum := Submodule.finrank_add_finrank_orthogonal V
  rw [rank,finrank_euclideanSpace,Fintype.card_fin] at sum
  omega

theorem unit_span (rank : finrank ℝ V = 1) :
    ∃ u : Axis (Fin 2), V = Submodule.span ℝ {u.val} := by
  have live : V ≠ ⊥ := by rintro rfl; simp at rank
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let v := ‖x‖⁻¹ • x
  have unit : ‖v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  have ne : v ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  refine ⟨⟨v,unit⟩,Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (V.smul_mem _ hx))
  exact (finrank_span_singleton ne).trans rank.symm

theorem unit_project (rank : finrank ℝ V = 1) :
    ∃ u : Axis (Fin 2), ∀ x, perpendicular V x = ⟪u.val,x⟫ • u.val := by
  obtain ⟨u,span⟩ := unit_span (rank_perp rank)
  refine ⟨u,fun x => ?_⟩
  simp only [perpendicular,span,Submodule.starProjection_unit_singleton ℝ u.property]

end CutOverlaps.History.Sim.Frame