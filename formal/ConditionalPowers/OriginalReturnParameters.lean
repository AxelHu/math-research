import ConditionalPowers.OriginalReturnScore
import Mathlib.Topology.Semicontinuity.Basic

/-! Compact operator coordinates for the test spaces. Orthogonality
and invariance are imposed by closed equations, uniformly across all
possible dimensions. -/

noncomputable section
open Set Function Filter Topology
open scoped Classical InnerProductSpace
namespace ConditionalPowers.OriginalReturnProducts.Sources.Axes
open OriginalSourceFamilies OriginalReturnClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Sources F}
  (A : S.Axes) (i : S.I)

def parameters : Set (A.Y i →L[ℝ] A.Y i) :=
  {P | ‖P‖ ≤ 1 ∧
    (∀ x y, ⟪x-P x,P y⟫_ℝ = 0) ∧
    ∀ g ∈ component (S.arm i), ∀ x,
      P (A.e i (g ((A.e i).symm (P x)))) = A.e i (g ((A.e i).symm (P x)))}

theorem parameters_closed : IsClosed (A.parameters i) := by
  unfold parameters
  rw [setOf_and,setOf_and]
  refine (isClosed_le continuous_norm continuous_const).inter (IsClosed.inter ?_ ?_)
  · simp only [setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    exact isClosed_eq (by fun_prop) continuous_const
  · simp only [setOf_forall]
    apply isClosed_iInter
    intro g
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro x
    exact isClosed_eq (by fun_prop) (by fun_prop)

theorem parameters_compact : IsCompact (A.parameters i) := by
  apply (isCompact_closedBall (0 : A.Y i →L[ℝ] A.Y i) 1).of_isClosed_subset
    (A.parameters_closed i)
  intro P h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact h.1

instance compactParameters : CompactSpace ↥(A.parameters i) :=
  isCompact_iff_compactSpace.mp (A.parameters_compact i)

abbrev FamilyParameters := ∀ i : S.I, ↥(A.parameters i)

def space (P : A.parameters i) : Submodule ℝ (Space (S.arm i)) :=
  P.val.toLinearMap.range.comap (A.e i).toLinearEquiv.toLinearMap

theorem invariant (P : A.parameters i) : Preserved (S.arm i) (A.space i P) := by
  intro g hg v hv
  obtain ⟨x,hx⟩ := hv
  change P.val x = A.e i v at hx
  have h := P.property.2.2 g hg x
  rw [hx,(A.e i).symm_apply_apply] at h
  exact ⟨_,h⟩

theorem projector (P : A.parameters i) :
    ((A.space i P).map (A.e i).toLinearEquiv.toLinearMap).starProjection = P.val := by
  have eq : (A.space i P).map (A.e i).toLinearEquiv.toLinearMap = P.val.toLinearMap.range :=
    Submodule.map_comap_eq_of_surjective (A.e i).surjective _
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [eq]
    exact ⟨x,rfl⟩
  · intro z hz
    rw [eq] at hz
    obtain ⟨y,rfl⟩ := hz
    exact P.property.2.1 x y

def asTest (p : A.FamilyParameters) : S.Test where
  V i := A.space i (p i)
  inv i := A.invariant i (p i)

def asParameter (V : Submodule ℝ (Space (S.arm i))) (h : Preserved (S.arm i) V) :
    A.parameters i := by
  let W := V.map (A.e i).toLinearEquiv.toLinearMap
  refine ⟨W.starProjection, W.starProjection_norm_le, ?_, ?_⟩
  · exact fun x y => Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem y)
  · intro g hg x
    apply Submodule.starProjection_eq_self_iff.mpr
    obtain ⟨v,hv,e⟩ := W.starProjection_apply_mem x
    change A.e i v = W.starProjection x at e
    rw [← e,(A.e i).symm_apply_apply]
    exact ⟨_,h g hg v hv,rfl⟩

theorem asTest_onto (T : S.Test) : ∃ p : A.FamilyParameters, A.asTest p = T := by
  refine ⟨fun i => A.asParameter i (T.V i) (T.inv i),?_⟩
  have eq (i : S.I) : A.space i (A.asParameter i (T.V i) (T.inv i)) = T.V i := by
    change ((T.V i).map (A.e i).toLinearEquiv.toLinearMap).starProjection.toLinearMap.range.comap
      (A.e i).toLinearEquiv.toLinearMap = T.V i
    rw [Submodule.range_starProjection,Submodule.comap_map_eq_of_injective (A.e i).injective]
  cases T
  unfold asTest
  rw [Test.mk.injEq]
  exact funext eq

end ConditionalPowers.OriginalReturnProducts.Sources.Axes
