import JointRank.Linear
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# One common basis for an entire chain of subspaces

Each basis vector may be required to come from a prescribed pool, provided
that the pool generates the ambient space and its intersection with each
member of the chain spans that member. An arbitrary chain is allowed.
-/

open Finset Module Submodule

noncomputable section

namespace JointRank

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- An adapted independent generating set, regarded as a set of vectors. -/
structure Adapted (s : Set (Submodule K E)) (B : Set E) : Prop where
  independent : LinearIndepOn K id B
  full : span K B = ⊤
  spans : ∀ U ∈ s, span K (B ∩ (U : Set E)) = U

/-- Finite dimension makes every chain of distinct subspaces finite. -/
theorem chain_finite (s : Set (Submodule K E)) (hs : IsChain (· ≤ ·) s) :
    s.Finite := by
  let d : Submodule K E → ℕ := fun U => finrank K U
  have hd : (d '' s).Finite := by
    apply (Set.finite_Iic (finrank K E)).subset
    rintro _ ⟨U, _, rfl⟩
    exact Submodule.finrank_le U
  apply hd.of_finite_image
  intro U hU V hV he
  rcases hs.total hU hV with h | h
  · exact Submodule.eq_of_le_of_finrank_le h (le_of_eq he.symm)
  · exact (Submodule.eq_of_le_of_finrank_le h (le_of_eq he)).symm

private theorem chain_extend (s : Finset (Submodule K E)) (G : Set E)
    (hs : IsChain (· ≤ ·) (s : Set (Submodule K E)))
    (hg : ∀ U ∈ s, span K (G ∩ (U : Set E)) = U)
    (P : Submodule K E) (hp : ∀ U ∈ s, U ≤ P)
    (hgp : span K (G ∩ (P : Set E)) = P) :
    ∃ B : Set E, B ⊆ G ∩ (P : Set E) ∧ LinearIndepOn K id B ∧
      span K B = P ∧ ∀ U ∈ s, span K (B ∩ (U : Set E)) = U := by
  classical
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | hn
    · subst s
      have h0 := linearIndepOn_empty K (id : E → E)
      have hsub : (∅ : Set E) ⊆ G ∩ (P : Set E) := Set.empty_subset _
      exact ⟨h0.extend hsub, h0.extend_subset hsub, h0.linearIndepOn_extend hsub,
        (h0.span_extend_eq_span hsub).trans hgp, by simp⟩
    obtain ⟨V, hv, hmax⟩ := s.exists_max_image (fun U => finrank K U) hn
    have hl : ∀ U ∈ s.erase V, U ≤ V := by
      intro U hu
      have hu' := (mem_erase.mp hu).2
      rcases hs.total hu' hv with h | h
      · exact h
      · exact (Submodule.eq_of_le_of_finrank_le h (hmax U hu')).symm.le
    have hc : IsChain (· ≤ ·) ((s.erase V : Finset _) : Set (Submodule K E)) :=
      hs.mono (fun _ h => (mem_erase.mp h).2)
    obtain ⟨C, hcg, hi, hcv, hsp⟩ := ih (s.erase V) (erase_ssubset hv) hc
      (fun U hu => hg U (mem_erase.mp hu).2) V hl (hg V hv)
    have hsub : C ⊆ G ∩ (P : Set E) :=
      fun _ h => ⟨(hcg h).1, hp V hv (hcg h).2⟩
    refine ⟨hi.extend hsub, hi.extend_subset hsub, hi.linearIndepOn_extend hsub,
      (hi.span_extend_eq_span hsub).trans hgp, ?_⟩
    intro U hu
    refine le_antisymm (span_le.mpr Set.inter_subset_right) ?_
    by_cases he : U = V
    · subst U
      exact hcv.ge.trans (span_mono (fun _ h => ⟨hi.subset_extend hsub h, (hcg h).2⟩))
    · exact (hsp U (mem_erase_of_ne_of_mem he hu)).ge.trans
        (span_mono (Set.inter_subset_inter_left _ (hi.subset_extend hsub)))

theorem adapted_from_pool (s : Set (Submodule K E)) (hs : IsChain (· ≤ ·) s)
    (G : Set E) (hfull : span K G = ⊤) (hg : ∀ U ∈ s, span K (G ∩ (U : Set E)) = U) :
    ∃ B : Set E, B ⊆ G ∧ Adapted s B := by
  classical
  let t := (chain_finite s hs).toFinset
  have he : (t : Set (Submodule K E)) = s := Set.Finite.coe_toFinset _
  obtain ⟨B, hbg, hi, htop, hsp⟩ := chain_extend t G (by rw [he]; exact hs)
    (fun U hu => hg U (he ▸ (show U ∈ (t : Set _) from hu))) ⊤
    (fun _ _ => le_top) (by simpa using hfull)
  refine ⟨B, fun _ h => (hbg h).1, hi, htop, ?_⟩
  intro U hu
  exact hsp U (show U ∈ (t : Set _) by rwa [he])

theorem adapted_exists (s : Set (Submodule K E)) (hs : IsChain (· ≤ ·) s) :
    ∃ B : Set E, Adapted s B := by
  obtain ⟨B, _, hb⟩ := adapted_from_pool s hs Set.univ span_univ (by simp)
  exact ⟨B, hb⟩

variable {s : Set (Submodule K E)} {B : Set E}

omit [FiniteDimensional K E] in
theorem Adapted.is_basis (h : Adapted s B) :
    ∃ b : Module.Basis B K E, ∀ i, b i = (i : E) := by
  have hs : ⊤ ≤ span K (Set.range (fun i : B => (i : E))) := by
    simpa only [Subtype.range_coe] using h.full.ge
  exact ⟨Module.Basis.mk h.independent.linearIndependent hs, fun i => by simp⟩

theorem Adapted.finite (h : Adapted s B) : Finite B :=
  h.independent.linearIndependent.finite

omit [FiniteDimensional K E] in
theorem Adapted.card [Fintype B] (h : Adapted s B) : Fintype.card B = finrank K E := by
  obtain ⟨b, _⟩ := h.is_basis
  exact (Module.finrank_eq_card_basis b).symm

/-- The basis vectors spanning U. -/
def inside (B : Set E) [Fintype B] (U : Submodule K E) : Finset B := by
  classical
  exact univ.filter (fun i : B => (i : E) ∈ U)

/-- The basis vectors surviving in the quotient by U. -/
def outside (B : Set E) [Fintype B] (U : Submodule K E) : Finset B := by
  classical
  exact univ.filter (fun i : B => (i : E) ∉ U)

section Counts

omit [FiniteDimensional K E]
variable [Fintype B]

@[simp]
theorem mem_inside (U : Submodule K E) (i : B) :
    i ∈ inside B U ↔ (i : E) ∈ U := by
  classical
  simp [inside]

@[simp]
theorem mem_outside (U : Submodule K E) (i : B) :
    i ∈ outside B U ↔ (i : E) ∉ U := by
  classical
  simp [outside]

theorem Adapted.inside_span (h : Adapted s B) {U : Submodule K E} (hU : U ∈ s) :
    span K (Set.range (fun i : inside B U => ((i : B) : E))) = U := by
  have he : Set.range (fun i : inside B U => ((i : B) : E)) = B ∩ (U : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val.property, (mem_inside _ _).mp i.property⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨⟨x, hx⟩, (mem_inside _ _).mpr hx'⟩, rfl⟩
  rw [he]
  exact h.spans _ hU

theorem Adapted.inside_card (h : Adapted s B) {U : Submodule K E} (hU : U ∈ s) :
    (inside B U).card = finrank K U := by
  have hi : LinearIndependent K (fun i : inside B U => ((i : B) : E)) :=
    h.independent.linearIndependent.comp (fun i : inside B U => (i : B)) Subtype.val_injective
  have he := linearIndependent_iff_card_eq_finrank_span.mp hi
  change Fintype.card (inside B U) =
    finrank K (span K (Set.range (fun i : inside B U => ((i : B) : E)))) at he
  rw [h.inside_span hU, Fintype.card_coe] at he
  exact he

theorem Adapted.outside_card (h : Adapted s B) {U : Submodule K E} (hU : U ∈ s) :
    (outside B U).card + finrank K U = finrank K E := by
  classical
  rw [← h.inside_card hU, ← h.card, add_comm, ← card_univ]
  exact card_filter_add_card_filter_not (fun i : B => (i : E) ∈ U)

variable {Y : Type*} [AddCommGroup Y] [Module K Y]

/-- Removing precisely the basis vectors killed by a linear map still spans
its range. Adaptation to the kernel will give independence as well. -/
theorem Adapted.image_span (h : Adapted s B) (T : E →ₗ[K] Y) :
    span K (Set.range (fun i : outside B T.ker => T ((i : B) : E))) = LinearMap.range T := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  apply LinearMap.range_le_iff_comap.mpr
  apply top_unique
  rw [← h.full, span_le]
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hk : x ∈ T.ker
  · rw [LinearMap.mem_ker.mp hk]
    exact zero_mem _
  · exact subset_span ⟨⟨⟨x, hx⟩, (mem_outside _ _).mpr hk⟩, rfl⟩

end Counts

variable [Fintype B] {Y : Type*} [AddCommGroup Y] [Module K Y]

theorem Adapted.image_card (h : Adapted s B) (T : E →ₗ[K] Y) (hk : T.ker ∈ s) :
    (outside B T.ker).card = finrank K (LinearMap.range T) :=
  Nat.add_right_cancel ((h.outside_card hk).trans T.finrank_range_add_finrank_ker.symm)

theorem Adapted.image_independent (h : Adapted s B) (T : E →ₗ[K] Y) (hk : T.ker ∈ s) :
    LinearIndependent K (fun i : outside B T.ker => T ((i : B) : E)) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (outside B T.ker) =
    finrank K (span K (Set.range (fun i : outside B T.ker => T ((i : B) : E))))
  rw [h.image_span, Fintype.card_coe]
  exact h.image_card T hk

end JointRank
