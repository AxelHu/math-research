import Mathlib.Tactic

/-!
# Orbit spans and dimensions

Only the inclusion of the two rotation groups is needed for the algebra.
No topological closure or irreducibility assumption is built into an orbit test.
-/

namespace CompactOrbit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subspace invariant under every element of the specified subgroup. -/
def Stable (G : Subgroup (E ≃ₗ[ℝ] E)) (U : Submodule ℝ E) : Prop :=
  ∀ g ∈ G, ∀ x ∈ U, g x ∈ U

/-- The span of all images, including the identity image. -/
def hull (G : Subgroup (E ≃ₗ[ℝ] E)) (U : Submodule ℝ E) : Submodule ℝ E :=
  ⨆ g : G, U.map g.val.toLinearMap

variable {G H : Subgroup (E ≃ₗ[ℝ] E)} {U V W Q : Submodule ℝ E}

theorem Stable.subgroup (h : Stable G U) (hle : H ≤ G) : Stable H U :=
  fun g hg => h g (hle hg)

theorem Stable.inf (h : Stable G U) (hV : Stable G V) : Stable G (U ⊓ V) :=
  fun g hg x hx => ⟨h g hg x hx.1, hV g hg x hx.2⟩

theorem stable_bot : Stable G ⊥ := by
  intro g hg x hx
  change x = 0 at hx
  rw [hx, map_zero]
  exact Submodule.zero_mem _

theorem stable_top : Stable G ⊤ :=
  fun _ _ _ _ => Submodule.mem_top

theorem orbit_mem (U : Submodule ℝ E) {g : E ≃ₗ[ℝ] E} (hg : g ∈ G)
    {x : E} (hx : x ∈ U) : g x ∈ hull G U :=
  (le_iSup (fun k : G => U.map k.val.toLinearMap) ⟨g, hg⟩ :
    U.map g.toLinearMap ≤ hull G U) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

theorem le_hull : U ≤ hull G U :=
  fun _ hx => orbit_mem U G.one_mem hx

theorem hull_le (h : U ≤ V) (hv : Stable G V) : hull G U ≤ V := by
  refine iSup_le ?_
  intro g y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  exact hv g g.property x (h hx)

theorem stable_hull : Stable G (hull G U) := by
  intro g hg
  change hull G U ≤ (hull G U).comap g.toLinearMap
  refine iSup_le ?_
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  exact orbit_mem U (G.mul_mem hg k.property) hx

theorem Stable.hull_eq (h : Stable G U) : hull G U = U :=
  le_antisymm (hull_le le_rfl h) le_hull

/-- Real-valued dimension, for use alongside normalized entropy. -/
noncomputable def dim (U : Submodule ℝ E) : ℝ := Module.finrank ℝ U

@[simp] theorem dim_bot : dim (⊥ : Submodule ℝ E) = 0 := by simp [dim]

variable [FiniteDimensional ℝ E]

theorem dim_mono (h : U ≤ V) : dim U ≤ dim V :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

theorem dim_step (h : U < V) : dim U + 1 ≤ dim V := by
  unfold dim
  exact_mod_cast (Submodule.finrank_lt_finrank_of_lt h : Module.finrank ℝ U + 1 ≤ _)

theorem dim_sum (U Q : Submodule ℝ E) :
    dim (U ⊔ Q) + dim (U ⊓ Q) = dim U + dim Q := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U Q

/-- Dimension of the image modulo a fixed subspace is monotone. -/
theorem quotient_mono (h : U ≤ V) (Q : Submodule ℝ E) :
    dim U - dim (U ⊓ Q) ≤ dim V - dim (V ⊓ Q) := by
  linarith [dim_sum U Q, dim_sum V Q, dim_mono (show U ⊔ Q ≤ V ⊔ Q from sup_le_sup h le_rfl)]

end CompactOrbit
