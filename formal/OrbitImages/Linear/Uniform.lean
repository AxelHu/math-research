import OrbitImages.Linear.Action

/-! Uniform control of every power on the unit sphere of the subspace
fixed by the identity component. The sphere may be empty. -/

open Set Filter Topology

namespace OrbitLinear.Action

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Action G E)

theorem small_on_fixed :
    ∀ᶠ g in 𝓝 (1 : G), ∀ n : ℕ, ∀ x ∈ A.fixed,
      ‖A.app (g^n) x - x‖ ≤ ‖x‖ / 2 := by
  let S := (A.fixed : Set E) ∩ Metric.sphere (0 : E) 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left A.closed_fixed
  let U := {p : G × E | ‖A.app p.1 p.2 - p.2‖ < 1/2}
  have ho : IsOpen U := isOpen_lt (A.cont.sub continuous_snd).norm continuous_const
  have hs : connectedComponent (1 : G) ×ˢ S ⊆ U := by
    rintro ⟨h,x⟩ ⟨hh,hx,_⟩
    change ‖A.app h x - x‖ < 1/2
    rw [(A.fixed_iff x).1 hx h hh, sub_self, norm_zero]
    exact one_half_pos
  obtain ⟨V, Z, hV, _, hc, hZ, hp⟩ :=
    generalized_tube_lemma isClosed_connectedComponent.isCompact hS ho hs
  filter_upwards [powers_near_component hV hc] with g hg n x hx
  by_cases hz : x = 0
  · simp [hz]
  have hpos := norm_pos_iff.mpr hz
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ S := by
    refine ⟨A.fixed.smul_mem _ hx, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz
  have he : ‖A.app (g^n) y - y‖ < 1/2 :=
    hp (show (g^n,y) ∈ V ×ˢ Z from ⟨hg n, hZ hy⟩)
  dsimp [y] at he
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_lt_iff₀ hpos] at he
  linarith

end OrbitLinear.Action
