import CompactOrbit.Orbit

/-!
# Strict tests from attained quotient costs

The zero-intersection case is separated from the incidence tests. An infimum of
strict upper bounds alone would not justify the converse.
-/

namespace CompactOrbit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cost of observing V through the exact quotient Q. -/
noncomputable def cost (R : Submodule ℝ E → ℝ) (V Q : Submodule ℝ E) : ℝ :=
  dim V - dim (V ⊓ Q) + R Q

/-- Both sides of an attained formula, with the same list for all V. -/
structure Formula (F R : Submodule ℝ E → ℝ) (table : Set (Submodule ℝ E)) : Prop where
  lower : ∀ V, ∀ Q ∈ table, F V ≤ cost R V Q
  attains : ∀ V, ∃ Q ∈ table, F V = cost R V Q

/-- The strict orbit test in the projection theorem. -/
def Strict (H : Subgroup (E ≃ₗ[ℝ] E)) (F : Submodule ℝ E → ℝ)
    (V : Submodule ℝ E) : Prop :=
  ∀ U ≤ V, U ≠ ⊥ → dim U < F (hull H U)

/-- No nonzero H-invariant subspace lies in V. -/
def Avoids (H : Subgroup (E ≃ₗ[ℝ] E)) (V : Submodule ℝ E) : Prop :=
  ∀ U ≤ V, Stable H U → U = ⊥

/-- Incidence tests on nonzero intersections only. -/
def Incidence (R : Submodule ℝ E → ℝ) (table : Set (Submodule ℝ E))
    (V : Submodule ℝ E) : Prop :=
  ∀ Q ∈ table, V ⊓ Q ≠ ⊥ → dim (V ⊓ Q) < R Q

variable [FiniteDimensional ℝ E]
variable {G H : Subgroup (E ≃ₗ[ℝ] E)} {V U : Submodule ℝ E}
  {F R : Submodule ℝ E → ℝ} {table : Set (Submodule ℝ E)}

omit [FiniteDimensional ℝ E] in
theorem Strict.avoids (h : Strict H F V) (hF : ∀ W, F W ≤ dim W) : Avoids H V := by
  intro W hw hs
  by_contra hne
  have hlt := h W hw hne
  rw [hs.hull_eq] at hlt
  exact hlt.not_ge (hF W)

omit [FiniteDimensional ℝ E] in
theorem Strict.incidence (h : Strict H F V) (hHG : H ≤ G)
    (hinv : ∀ Q ∈ table, Stable G Q) (hf : Formula F R table) :
    Incidence R table V := by
  intro Q hQ hne
  have hsub : hull H (V ⊓ Q) ≤ Q := hull_le inf_le_right ((hinv Q hQ).subgroup hHG)
  apply (h _ inf_le_left hne).trans_le
  simpa [cost, inf_eq_left.mpr hsub] using hf.lower (hull H (V ⊓ Q)) Q hQ

theorem Avoids.hull_step (h : Avoids H V) (hu : U ≤ V) (hne : U ≠ ⊥) :
    dim U + 1 ≤ dim (hull H U) := by
  apply dim_step
  exact lt_of_le_of_ne le_hull fun he => hne (h U hu (he.symm ▸ stable_hull))

theorem strict_iff (hHG : H ≤ G) (hinv : ∀ Q ∈ table, Stable G Q)
    (hf : Formula F R table) (hF : ∀ W, F W ≤ dim W)
    (hzero : 0 ≤ R ⊥) (hpos : ∀ Q ∈ table, Q ≠ ⊥ → 0 < R Q) :
    Strict H F V ↔ Avoids H V ∧ Incidence R table V := by
  refine ⟨fun h => ⟨h.avoids hF, h.incidence hHG hinv hf⟩, ?_⟩
  rintro ⟨ha, hi⟩ U hu hne
  obtain ⟨Q, hQ, he⟩ := hf.attains (hull H U)
  rw [he, cost]
  have hd := quotient_mono (show U ≤ hull H U from le_hull) Q
  by_cases hdis : U ⊓ Q = ⊥
  · by_cases heq : Q = ⊥
    · subst Q
      simp only [inf_bot_eq, dim_bot]
      linarith [ha.hull_step hu hne]
    rw [hdis, dim_bot] at hd
    linarith [hpos Q hQ heq]
  · have hsub : U ⊓ Q ≤ V ⊓ Q := inf_le_inf hu le_rfl
    have hv : V ⊓ Q ≠ ⊥ := fun heq => hdis (eq_bot_iff.mpr (hsub.trans_eq heq))
    linarith [hi Q hQ hv, dim_mono hsub]

end CompactOrbit
