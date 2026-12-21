import CompactOrbit.Pairs

/-!
# Strictness on moving planes

The topology is the operator-norm topology on the orthogonal projectors. We
work with compact families, including families containing the zero plane.
-/

noncomputable section
namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {G : Subgroup (E ≃ₗ[ℝ] E)} {F : Submodule ℝ E → ℝ}
  {K : Set (Op E)}

/-- The three coordinates represent V, U ≤ V of positive rank, and a stable
plane containing U. -/
def witnesses (G : Subgroup (E ≃ₗ[ℝ] E)) (K : Set (Op E)) : Set (Op E × Op E × Op E) :=
  (K ×ˢ pairs G ⊤ 1) ∩ (fun z => (z.2.1, z.1)) ⁻¹' nestedOps E

def surplus (F : Submodule ℝ E → ℝ) (z : Op E × Op E × Op E) : ℝ :=
  F (plane z.2.2) - tr z.2.1

theorem compact_witnesses (G : Subgroup (E ≃ₗ[ℝ] E)) (hk : IsCompact K) :
    IsCompact (witnesses G K) :=
  (hk.prod (compact_pairs G ⊤ 1)).inter_right
    (closed_nestedOps.preimage ((continuous_fst.comp continuous_snd).prodMk continuous_fst))

theorem Profile.surplus_lsc (p : Profile F) : LowerSemicontinuous (surplus F) := by
  change LowerSemicontinuous (fun z : Op E × Op E × Op E => F (plane z.2.2) - tr z.2.1)
  simp only [sub_eq_add_neg]
  exact (p.lsc.comp (continuous_snd.comp continuous_snd)).add
    (continuous_tr.comp (continuous_fst.comp continuous_snd)).neg.lowerSemicontinuous

theorem Profile.witness_positive (p : Profile F) (hK : K ⊆ projectors E)
    (hs : ∀ A ∈ K, Strict G F (plane A)) :
    ∀ z ∈ witnesses G K, 0 < surplus F z := by
  rintro ⟨A, B, C⟩ ⟨⟨ha, ⟨⟨⟨⟨hb, _⟩, ht⟩, ⟨hc, hi⟩⟩, hbc⟩⟩, hba⟩
  change 1 ≤ tr B at ht
  rw [tr_eq_dim hb] at ht
  have hne : plane B ≠ ⊥ := by intro he; rw [he, dim_bot] at ht; linarith
  have hle := hull_le ((nested_iff hc).mp hbc) ((invariant_iff hc).mp hi)
  have hl := hs A ha (plane B) ((nested_iff (hK ha)).mp hba) hne
  change 0 < F (plane C) - tr B
  rw [tr_eq_dim hb]
  exact sub_pos.mpr (hl.trans_le (p.mono hle))

theorem canonical_witness {A : Op E} {U : Submodule ℝ E}
    (ha : A ∈ K) (hA : A ∈ projectors E) (hu : U ≤ plane A) (hne : U ≠ ⊥) :
    (A, U.starProjection, (hull G U).starProjection) ∈ witnesses G K := by
  have hr : 1 ≤ dim U := by simpa using dim_step (bot_lt_iff_ne_bot.mpr hne)
  refine ⟨⟨ha, pair_of_subspace G le_top hr⟩, (nested_iff hA).mpr ?_⟩
  rwa [plane_projection]

@[simp] theorem canonical_surplus (A : Op E) (F : Submodule ℝ E → ℝ)
    (G : Subgroup (E ≃ₗ[ℝ] E)) (U : Submodule ℝ E) :
    surplus F (A, U.starProjection, (hull G U).starProjection) = F (hull G U) - dim U := by
  simp only [surplus, tr_eq_dim (projection_mem U), plane_projection]

theorem Profile.compact_gap (p : Profile F) (hk : IsCompact K) (hK : K ⊆ projectors E)
    (hs : ∀ A ∈ K, Strict G F (plane A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A ∈ K, ∀ U ≤ plane A, U ≠ ⊥ → dim U + ε ≤ F (hull G U) := by
  by_cases hn : (witnesses G K).Nonempty
  · obtain ⟨z, hz, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hn
      (compact_witnesses G hk) (p.surplus_lsc.lowerSemicontinuousOn _)
    refine ⟨surplus F z, p.witness_positive hK hs z hz, ?_⟩
    intro A ha U hu hne
    have he := hmin (canonical_witness ha (hK ha) hu hne)
    simp only [Set.mem_setOf_eq, canonical_surplus] at he
    linarith
  · exact ⟨1, one_pos, fun _ ha _ hu hne =>
      (hn ⟨_, canonical_witness ha (hK ha) hu hne⟩).elim⟩

/-- The complement in the space of projectors is compact. -/
theorem Profile.compact_failure (p : Profile F) (G : Subgroup (E ≃ₗ[ℝ] E)) :
    IsCompact {A ∈ projectors E | ¬Strict G F (plane A)} := by
  let S := witnesses G (projectors E) ∩ surplus F ⁻¹' Set.Iic 0
  have hs : IsCompact S :=
    (compact_witnesses G compact_projectors).inter_right (p.surplus_lsc.isClosed_preimage _)
  suffices h : {A ∈ projectors E | ¬Strict G F (plane A)} = Prod.fst '' S by
    rw [h]
    exact hs.image continuous_fst
  ext A
  constructor
  · rintro ⟨ha, hn⟩
    unfold Strict at hn
    push Not at hn
    obtain ⟨U, hu, hne, he⟩ := hn
    refine ⟨_, ⟨canonical_witness (G := G) ha ha hu hne, ?_⟩, rfl⟩
    exact (show surplus F (A, U.starProjection, (hull G U).starProjection) ≤ 0 by
      rw [canonical_surplus]; linarith)
  · rintro ⟨⟨D, B, C⟩, ⟨⟨⟨hd, hbc⟩, hbd⟩, he⟩, rfl⟩
    refine ⟨hd, ?_⟩
    intro h
    have hpos := p.witness_positive (Set.singleton_subset_iff.mpr hd)
      (G := G) (by simpa using h) (D,B,C) ⟨⟨rfl, hbc⟩, hbd⟩
    exact hpos.not_ge he

theorem Profile.open_strict (p : Profile F) (G : Subgroup (E ≃ₗ[ℝ] E)) :
    IsOpen {A : projectors E | Strict G F (plane A.val)} := by
  have h := (p.compact_failure G).isClosed.isOpen_compl.preimage
    (continuous_subtype_val (p := fun x : Op E => x ∈ projectors E))
  convert h using 1
  ext A
  simp

end CompactOrbit
