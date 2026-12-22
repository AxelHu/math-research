import EntropySubgroups.Section.Step

/-!
# Choosing a step near a prescribed subgroup

Refine an interval of subgroups on just the side of the prescribed subgroup
that contains the target entropy. At each refinement the cardinal gap drops.
Thus we only need to exhibit the two adjacent terms of a possible series.
-/

noncomputable section

open Real

namespace EntropySubgroups.Section

variable {G : Type*} [AddCommGroup G]

private theorem card_strict [Finite G] {A B : AddSubgroup G} (h : A < B) :
    Nat.card A < Nat.card B := by
  simpa [Set.ncard] using Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr h)

private theorem log_mono [Finite G] {A B : AddSubgroup G} (h : A ≤ B) :
    log (Nat.card A) ≤ log (Nat.card B) := by
  rcases h.eq_or_lt with he | hl
  · rw [he]
  · exact log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast (card_strict hl).le)

private theorem chain_slice [Finite G] (A B : AddSubgroup G) {u : ℝ} (hlt : A < B)
    (ha : log (Nat.card A) ≤ u) (hb : u ≤ log (Nat.card B)) :
    ∃ S : Step G, A ≤ S.U ∧ S.W ≤ B ∧ S.a ≤ u ∧ u ≤ S.b := by
  by_cases hc : A ⋖ B
  · obtain ⟨S, rfl, rfl⟩ := step_of_cover hc
    exact ⟨S, le_rfl, le_rfl, ha, hb⟩
  obtain ⟨C, hac, hcb⟩ := (not_covBy_iff hlt).mp hc
  rcases le_total u (log (Nat.card C)) with hu | hu
  · obtain ⟨S, hs, ht, h⟩ := chain_slice A C hac ha hu
    exact ⟨S, hs, ht.trans hcb.le, h⟩
  · obtain ⟨S, hs, ht, h⟩ := chain_slice C B hcb hu hb
    exact ⟨S, hac.le.trans hs, ht, h⟩
termination_by Nat.card B - Nat.card A
decreasing_by
  · exact Nat.sub_lt_sub_right (card_strict hac).le (card_strict hcb)
  · exact Nat.sub_lt_sub_left (card_strict hlt) (card_strict hac)

variable [Finite G]

/-- The chosen section is comparable with the reference subgroup.
This stronger form records that one endpoint lies between its log size and u. -/
theorem exists_step_comparable [Nontrivial G] (V : AddSubgroup G)
    {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ log (Nat.card G)) :
    ∃ S : Step G, S.a ≤ u ∧ u ≤ S.b ∧ (S.W ≤ V ∨ V ≤ S.U) := by
  have hbot : log (Nat.card (⊥ : AddSubgroup G)) ≤ u := by
    rwa [AddSubgroup.card_bot, Nat.cast_one, log_one]
  have htop : u ≤ log (Nat.card (⊤ : AddSubgroup G)) := by
    rwa [AddSubgroup.card_top]
  by_cases h : ⊥ < V ∧ u ≤ log (Nat.card V)
  · obtain ⟨S, _, hw, ha, hb⟩ := chain_slice ⊥ V h.1 hbot h.2
    exact ⟨S, ha, hb, Or.inl hw⟩
  have h' : V < ⊤ ∧ log (Nat.card V) ≤ u := by
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ V) with hv | hv
    · rw [← hv]
      exact ⟨bot_lt_top, hbot⟩
    · have hu' := lt_of_not_ge fun hle => h ⟨hv, hle⟩
      exact ⟨lt_top_iff_ne_top.mpr (fun he => hu'.not_ge (he.symm ▸ htop)), hu'.le⟩
  obtain ⟨S, hs, _, ha, hb⟩ := chain_slice V ⊤ h'.1 h'.2 htop
  exact ⟨S, ha, hb, Or.inr hs⟩

/-- A nearby subgroup gives a prime section straddling the target entropy.
The trivial ambient group is excluded since it has no proper section. -/
theorem exists_step [Nontrivial G] (V : AddSubgroup G) {u R : ℝ}
    (hu : 0 ≤ u) (ht : u ≤ log (Nat.card G)) (hR : |u - log (Nat.card V)| ≤ R) :
    ∃ S : Step G, S.a ≤ u ∧ u ≤ S.b ∧ min (u - S.a) (S.b - u) ≤ R := by
  obtain ⟨S, ha, hb, hs⟩ := exists_step_comparable V hu ht
  refine ⟨S, ha, hb, ?_⟩
  rcases hs with h | h
  · apply (min_le_right _ _).trans
    unfold Step.b
    linarith only [log_mono h, (abs_le.mp hR).1]
  · apply (min_le_left _ _).trans
    unfold Step.a
    linarith only [log_mono h, (abs_le.mp hR).2]

end EntropySubgroups.Section
