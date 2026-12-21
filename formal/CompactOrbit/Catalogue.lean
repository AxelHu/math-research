import CompactOrbit.Orbit

/-!
# A countable catalogue from exact coincidences

Each test i gives the largest admissible invariant subspace on which coincidence
i holds. Only finitely many successful tests are needed at any one subspace.
-/

namespace CompactOrbit

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {I : Type*}

def catalogue (D : I → Submodule ℝ E) : Set (Submodule ℝ E) :=
  insert ⊥ (Set.range (fun s : Finset I => s.inf D))

theorem catalogue_countable [Countable I] (D : I → Submodule ℝ E) :
    (catalogue D).Countable :=
  (Set.countable_range _).insert _

variable {G : Subgroup (E ≃ₗ[ℝ] E)} {D : I → Submodule ℝ E}

theorem stable_finset_inf (hd : ∀ i, Stable G (D i)) (s : Finset I) :
    Stable G (s.inf D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stable_top (G := G))
  | @insert i s hi ih =>
    rw [Finset.inf_insert]
    exact (hd i).inf ih

theorem catalogue_stable (hd : ∀ i, Stable G (D i)) :
    ∀ Q ∈ catalogue D, Stable G Q := by
  rintro Q (he | ⟨s, rfl⟩)
  · rw [he]
    exact stable_bot
  · exact stable_finset_inf hd s

variable [FiniteDimensional ℝ E]

/-- Rank descent with an explicit bound on the number of recorded tests. -/
theorem finite_tests (D : I → Submodule ℝ E) (Q P : Submodule ℝ E) (h : Q ≤ P) :
    ∃ s : Finset I, s.card + Module.finrank ℝ Q ≤ Module.finrank ℝ P ∧
      Q ≤ P ⊓ s.inf D ∧ ∀ i, Q ≤ D i ↔ P ⊓ s.inf D ≤ D i := by
  classical
  by_cases hall : ∀ i, Q ≤ D i → P ≤ D i
  · refine ⟨∅, ?_, ?_, ?_⟩
    · simpa using Submodule.finrank_mono h
    · simpa using h
    · intro i
      simp only [Finset.inf_empty, inf_top_eq]
      exact ⟨hall i, h.trans⟩
  push Not at hall
  obtain ⟨i, hq, hp⟩ := hall
  have hlt : P ⊓ D i < P := lt_of_le_of_ne inf_le_left (fun he =>
    hp (he ▸ (inf_le_right : P ⊓ D i ≤ D i)))
  obtain ⟨s, hc, hs, ht⟩ := finite_tests D Q (P ⊓ D i) (le_inf h hq)
  refine ⟨insert i s, ?_, ?_, ?_⟩
  · have hcard := Finset.card_insert_le i s
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · rwa [Finset.inf_insert, ← inf_assoc]
  · rwa [Finset.inf_insert, ← inf_assoc]
termination_by Module.finrank ℝ P
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hlt

theorem catalogue_extension (D : I → Submodule ℝ E) (Q : Submodule ℝ E) :
    ∃ W ∈ catalogue D, Q ≤ W ∧ ∀ i, Q ≤ D i ↔ W ≤ D i := by
  obtain ⟨s, _, hs, ht⟩ := finite_tests D Q ⊤ le_top
  simp only [top_inf_eq] at hs ht
  exact ⟨s.inf D, Set.mem_insert_of_mem _ ⟨s, rfl⟩, hs, ht⟩

end CompactOrbit
