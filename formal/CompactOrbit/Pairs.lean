import CompactOrbit.Attainment

/-!
# A compact two-plane problem

A witness consists of U below a given V, and a stable envelope W containing U.
The continuous rank constraint can include or exclude the zero plane.
-/

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def nestedOps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (Op E × Op E) := {z | ∀ x, z.2 (z.1 x) = z.1 x}

omit [FiniteDimensional ℝ E] in
theorem closed_nestedOps : IsClosed (nestedOps E) := by
  apply closed_all
  intro x
  exact isClosed_eq (continuous_snd.clm_apply (continuous_fst.clm_apply continuous_const))
    (continuous_fst.clm_apply continuous_const)

omit [FiniteDimensional ℝ E] in
theorem nested_iff {A B : Op E} (hB : B ∈ projectors E) :
    (A, B) ∈ nestedOps E ↔ plane A ≤ plane B := by
  constructor
  · rintro h x ⟨y, rfl⟩
    exact (projection_fixes hB).mp (h y)
  · exact fun h x => (projection_fixes hB).mpr (h (A.toLinearMap.mem_range_self x))

def pairs (G : Subgroup (E ≃ₗ[ℝ] E)) (V : Submodule ℝ E) (d : ℝ) :
    Set (Op E × Op E) :=
  (((projectors E ∩ inside V) ∩ {A | d ≤ tr A}) ×ˢ
    (projectors E ∩ invariantOps G)) ∩ nestedOps E

theorem compact_pairs (G : Subgroup (E ≃ₗ[ℝ] E)) (V : Submodule ℝ E) (d : ℝ) :
    IsCompact (pairs G V d) := by
  apply IsCompact.inter_right _ closed_nestedOps
  exact (((compact_projectors.inter_right (closed_inside V)).inter_right
    (isClosed_le continuous_const continuous_tr)).prod
    (compact_projectors.inter_right (closed_invariantOps G)))

variable {G : Subgroup (E ≃ₗ[ℝ] E)} {F : Submodule ℝ E → ℝ}
  {V U : Submodule ℝ E} {d : ℝ}

theorem pair_of_subspace (G : Subgroup (E ≃ₗ[ℝ] E)) (hv : U ≤ V) (hd : d ≤ dim U) :
    (U.starProjection, (hull G U).starProjection) ∈ pairs G V d := by
  have h := projection_mem U
  have hk := projection_mem (hull G U)
  refine ⟨⟨⟨⟨h, inside_iff.mpr ?_⟩, ?_⟩, ⟨hk, (invariant_iff hk).mpr ?_⟩⟩,
    (nested_iff hk).mpr ?_⟩
  · simpa only [plane_projection] using hv
  · change d ≤ tr U.starProjection
    rwa [tr_eq_dim h, plane_projection]
  · rw [plane_projection]
    exact stable_hull
  · rw [plane_projection, plane_projection]
    exact le_hull

/-- The least orbit surplus is attained as soon as the rank constraint is feasible. -/
theorem Profile.min_surplus (p : Profile F) (G : Subgroup (E ≃ₗ[ℝ] E)) (hd : d ≤ dim V) :
    ∃ U ≤ V, d ≤ dim U ∧ ∀ W ≤ V, d ≤ dim W →
      F (hull G U) - dim U ≤ F (hull G W) - dim W := by
  have hobj : LowerSemicontinuous (fun z : Op E × Op E => F (plane z.2) + -tr z.1) :=
    (p.lsc.comp continuous_snd).add
      (continuous_tr.comp continuous_fst).neg.lowerSemicontinuous
  obtain ⟨⟨A, B⟩, hab, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨_, pair_of_subspace G le_rfl hd⟩ (compact_pairs G V d) (hobj.lowerSemicontinuousOn _)
  rcases hab with ⟨⟨⟨⟨ha, hi⟩, ht⟩, ⟨hb, hs⟩⟩, hsub⟩
  change d ≤ tr A at ht
  rw [tr_eq_dim ha] at ht
  refine ⟨plane A, inside_iff.mp hi, ht, ?_⟩
  intro W hw hwd
  have he := hmin (pair_of_subspace G hw hwd)
  change F (plane B) + -tr A ≤ F (plane (hull G W).starProjection) + -tr W.starProjection at he
  rw [tr_eq_dim ha, tr_eq_dim (projection_mem W), plane_projection, plane_projection] at he
  have hle : hull G (plane A) ≤ plane B :=
    hull_le ((nested_iff hb).mp hsub) ((invariant_iff hb).mp hs)
  linarith [p.mono hle]

/-- Pointwise strictness has a uniform positive margin over all nonzero U below V. -/
theorem Profile.uniform_gap (p : Profile F) (h : Strict G F V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ≤ V, U ≠ ⊥ → dim U + ε ≤ F (hull G U) := by
  by_cases hV : V = ⊥
  · subst V
    exact ⟨1, one_pos, fun _ hu hne => (hne (eq_bot_iff.mpr hu)).elim⟩
  have rank : ∀ W : Submodule ℝ E, W ≠ ⊥ → 1 ≤ dim W := by
    intro W hw
    simpa using dim_step (bot_lt_iff_ne_bot.mpr hw)
  obtain ⟨U, hu, hd, hmin⟩ := p.min_surplus G (rank V hV)
  have hne : U ≠ ⊥ := by intro he; rw [he, dim_bot] at hd; linarith
  refine ⟨F (hull G U) - dim U, sub_pos.mpr (h U hu hne), ?_⟩
  intro W hw hn
  linarith [hmin W hw (rank W hn)]

/-- Only the lower, infimum side of the orbit estimate is needed below.
The upper inequalities follow from monotonicity and the increment estimate. -/
def OrbitBound (G : Subgroup (E ≃ₗ[ℝ] E)) (F : Submodule ℝ E → ℝ) : Prop :=
  ∀ V t, (∀ U ≤ V, t ≤ dim V - dim U + F (hull G U)) → t ≤ F V

theorem OrbitBound.formula (b : OrbitBound G F) (p : Profile F) :
    Formula F F {W | Stable G W} := by
  refine ⟨fun V W _ => p.le_cost V W, ?_⟩
  intro V
  have hd : 0 ≤ dim V := Nat.cast_nonneg _
  obtain ⟨U, hu, _, hmin⟩ := p.min_surplus G hd
  refine ⟨hull G U, stable_hull, le_antisymm (p.le_cost _ _) ?_⟩
  apply b
  intro W hw
  have hsub : U ≤ V ⊓ hull G U := le_inf hu le_hull
  unfold cost
  linarith [dim_mono hsub, hmin W hw (Nat.cast_nonneg _)]

end CompactOrbit
