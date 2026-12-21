import CompactOrbit.Orbit

/-!
# Compact models for invariant planes

All finite-dimensional Grassmannians are handled at once. A contraction
idempotent has rank equal to its trace and every plane has such a representative.
-/

noncomputable section

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →L[ℝ] E

def plane (A : Op E) : Submodule ℝ E := A.toLinearMap.range

def tr (A : Op E) : ℝ := LinearMap.trace ℝ E A.toLinearMap

def projectors (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (Op E) :=
  {A | ‖A‖ ≤ 1} ∩ {A | ∀ x, A (A x) = A x}

def invariantOps (G : Subgroup (E ≃ₗ[ℝ] E)) : Set (Op E) :=
  {A | ∀ g : G, ∀ x, A (g.val (A x)) = g.val (A x)}

def inside (P : Submodule ℝ E) : Set (Op E) := {A | ∀ x, A x ∈ P}

theorem closed_all {X : Type*} [TopologicalSpace X] {I : Type*} {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem continuous_tr : Continuous (tr (E := E)) :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional

theorem compact_projectors : IsCompact (projectors E) := by
  apply (isCompact_closedBall (0 : Op E) 1).of_isClosed_subset
  · apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    apply closed_all
    intro x
    exact isClosed_eq (continuous_id.clm_apply (continuous_id.clm_apply continuous_const))
      (continuous_id.clm_apply continuous_const)
  · intro A hA
    simpa only [Metric.mem_closedBall, dist_zero_right] using hA.1

theorem closed_inside (P : Submodule ℝ E) : IsClosed (inside P) := by
  apply closed_all
  intro x
  exact P.closed_of_finiteDimensional.preimage (continuous_id.clm_apply continuous_const)

theorem closed_invariantOps (G : Subgroup (E ≃ₗ[ℝ] E)) : IsClosed (invariantOps G) := by
  apply closed_all
  intro g
  apply closed_all
  intro x
  have hc : Continuous (fun A : Op E => g.val (A x)) :=
    g.val.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.clm_apply continuous_const)
  exact isClosed_eq (continuous_id.clm_apply hc) hc

@[simp] theorem plane_projection (P : Submodule ℝ E) : plane P.starProjection = P :=
  P.range_starProjection

theorem projection_mem (P : Submodule ℝ E) : P.starProjection ∈ projectors E :=
  ⟨P.starProjection_norm_le, fun x =>
    Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)⟩

variable {A : Op E} {G : Subgroup (E ≃ₗ[ℝ] E)} {P : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem projection_fixes (hA : A ∈ projectors E) {x : E} :
    A x = x ↔ x ∈ plane A := by
  refine ⟨fun he => ⟨x, he⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact hA.2 y

theorem tr_eq_dim (hA : A ∈ projectors E) : tr A = dim (plane A) := by
  have hp : LinearMap.IsProj (plane A) A.toLinearMap :=
    ⟨A.toLinearMap.mem_range_self, fun _ hx => (projection_fixes hA).mpr hx⟩
  exact hp.trace

omit [FiniteDimensional ℝ E] in
theorem inside_iff : A ∈ inside P ↔ plane A ≤ P := by
  constructor
  · rintro h x ⟨y, rfl⟩
    exact h y
  · exact fun h x => h (A.toLinearMap.mem_range_self x)

omit [FiniteDimensional ℝ E] in
theorem invariant_iff (hA : A ∈ projectors E) : A ∈ invariantOps G ↔ Stable G (plane A) := by
  constructor
  · rintro h g hg x ⟨y, rfl⟩
    exact (projection_fixes hA).mp (h ⟨g, hg⟩ y)
  · exact fun h g x => (projection_fixes hA).mpr
      (h g.val g.property (A x) (A.toLinearMap.mem_range_self x))

end CompactOrbit
