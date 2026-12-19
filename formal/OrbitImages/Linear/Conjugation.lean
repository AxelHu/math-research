import OrbitImages.Linear.Orthogonal

/-! Transport an invariant subspace by conjugating its orthogonal
projection. The conjugation representation is linear and jointly continuous. -/

noncomputable section
open Set

namespace OrbitLinear

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def conjugation (u : G →* Orth E) (hc : Continuous u) : Action G (E →L[ℝ] E) where
  app g :=
    { toFun := fun T => (u g).val.comp (T.comp (u g⁻¹).val)
      map_add' := by intro S T; ext x; simp
      map_smul' := by intro c T; ext x; simp }
  unit T := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inv_one, map_one]
    rfl
  mul g h T := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, map_mul]
    rfl
  cont := by
    have hu : Continuous fun g => (u g).val := continuous_subtype_val.comp hc
    exact (hu.comp continuous_fst).clm_comp
      (continuous_snd.clm_comp (hu.comp continuous_fst.inv))

theorem conjugate_projection (u : G →* Orth E) (hc : Continuous u) (g : G)
    (V : Submodule ℝ E) :
    (conjugation u hc).app g V.starProjection = (rotate (u g) V).starProjection := by
  rw [rotate_projection]
  change (u g).val.comp (V.starProjection.comp (u g⁻¹).val) = _
  rw [map_inv]

theorem invariant_iff (u : G →* Orth E) (hc : Continuous u) (V : Submodule ℝ E) :
    V.starProjection ∈ (conjugation u hc).fixed ↔
      ∀ g ∈ connectedComponent (1 : G), rotate (u g) V = V := by
  simp only [Action.fixed_iff, conjugate_projection, projection_injective.eq_iff]

end OrbitLinear
