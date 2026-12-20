import ConditionalPowers.OriginalReturnAffine
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Operator-norm topology on isometries, induced by the operator and
its inverse. In finite dimension this is a compact topological group.
These scoped instances are only used for the rotation statements. -/

noncomputable section
open Set Topology
namespace ConditionalPowers.OriginalRotationTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Rot (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V ≃ₗᵢ[ℝ] V
abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def op (f : Rot V) : Op V := f.toContinuousLinearEquiv.toContinuousLinearMap
def pair (f : Rot V) : Op V × Op V := (op f,op f⁻¹)

scoped instance top : TopologicalSpace (Rot V) := TopologicalSpace.induced pair inferInstance

theorem induced : IsInducing (pair (V := V)) := ⟨rfl⟩

theorem embedding : IsEmbedding (pair (V := V)) := by
  refine ⟨induced,?_⟩
  intro x y h
  exact LinearIsometryEquiv.ext fun z =>
    congrArg (fun p : Op V × Op V => p.1 z) h

scoped instance t2 : T2Space (Rot V) := embedding.t2Space

scoped instance group : IsTopologicalGroup (Rot V) where
  continuous_mul := by
    apply induced.continuous_iff.mpr
    let f := (induced (V := V)).continuous
    exact ((f.comp continuous_fst).fst.clm_comp (f.comp continuous_snd).fst).prodMk
      ((f.comp continuous_snd).snd.clm_comp (f.comp continuous_fst).snd)
  continuous_inv := by
    apply induced.continuous_iff.mpr
    exact induced.continuous.snd.prodMk induced.continuous.fst

theorem range_pair :
    range (pair (V := V)) =
    {p : Op V × Op V | (∀ x, ‖p.1 x‖ = ‖x‖) ∧
      p.1.comp p.2 = ContinuousLinearMap.id ℝ V ∧
      p.2.comp p.1 = ContinuousLinearMap.id ℝ V} := by
  ext p
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨f.norm_map,?_,?_⟩
    · exact ContinuousLinearMap.ext fun x => f.apply_symm_apply x
    · exact ContinuousLinearMap.ext fun x => f.symm_apply_apply x
  · rintro ⟨hn,hl,hr⟩
    let e : V ≃ₗ[ℝ] V :=
      { p.1.toLinearMap with
        invFun := p.2
        left_inv := fun x => congrArg (fun f : Op V => f x) hr
        right_inv := fun x => congrArg (fun f : Op V => f x) hl }
    let f : Rot V := ⟨e,hn⟩
    refine ⟨f,Prod.ext ?_ ?_⟩ <;> exact ContinuousLinearMap.ext fun _ => rfl

theorem closed_range : IsClosed (range (pair (V := V))) := by
  rw [range_pair]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · change IsClosed {p : Op V × Op V | ∀ x : V, ‖p.1 x‖ = ‖x‖}
    rw [setOf_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (continuous_fst.clm_apply continuous_const).norm continuous_const
  · exact isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const

theorem op_bound (f : Rot V) : ‖op f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (f.norm_map x).le

scoped instance compact [FiniteDimensional ℝ V] : CompactSpace (Rot V) := by
  refine ⟨?_⟩
  rw [induced.isCompact_iff,image_univ]
  apply (isCompact_closedBall (0 : Op V × Op V) 1).of_isClosed_subset closed_range
  rintro _ ⟨f,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (op_bound f) (op_bound f⁻¹)

end ConditionalPowers.OriginalRotationTopology
