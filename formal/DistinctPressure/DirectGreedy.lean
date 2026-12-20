import DistinctPressure.StationaryFamily

/-! Finite selection, with independence from the sum of all other choices. -/

namespace DistinctPressure

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem choose_independent_subspaces
    (U : W → Submodule K V) (eligible : W → Prop)
    (hfin : ∀ w, FiniteDimensional K (U w))
    (hchoose : ∀ E : Submodule K V, FiniteDimensional K E →
      ∃ w, eligible w ∧ Disjoint E (U w))
    (s : ℕ) :
    ∃ B : Fin s → W, (∀ i, eligible (B i)) ∧ iSupIndep (fun i => U (B i)) := by
  classical
  have hsup (t : Finset (Fin s)) (B : Fin s → W) :
      FiniteDimensional K (t.sup (fun i => U (B i)) : Submodule K V) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert i t hi ih =>
      rw [Finset.sup_insert]
      have hw := hfin (B i)
      exact Submodule.finiteDimensional_sup _ _
  have aux (t : Finset (Fin s)) :
      ∃ B : Fin s → W, (∀ i, eligible (B i)) ∧ t.SupIndep (fun i => U (B i)) := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw, _⟩ := hchoose ⊥ inferInstance
      exact ⟨fun _ => w, fun _ => hw, Finset.supIndep_empty _⟩
    | @insert i t hi ih =>
      obtain ⟨B, he, hb⟩ := ih
      obtain ⟨w, hw, hd⟩ := hchoose _ (hsup t B)
      let C := Function.update B i w
      have heq (j) (hj : j ∈ t) : U (C j) = U (B j) := by
        simp [C, Function.update_of_ne (show j ≠ i from ne_of_mem_of_not_mem hj hi)]
      refine ⟨C, ?_, ?_⟩
      · intro j
        by_cases hij : j = i
        · simpa [C, hij] using hw
        · simpa [C, hij] using he j
      · have ht : t.SupIndep (fun j => U (C j)) := hb.mono fun j hj => (heq j hj).le
        apply ht.insert
        rw [Finset.sup_congr rfl heq]
        simpa [C] using hd.symm
  obtain ⟨B, he, hb⟩ := aux Finset.univ
  exact ⟨B, he, iSupIndep_iff_supIndep_univ.mpr hb⟩

end DistinctPressure
