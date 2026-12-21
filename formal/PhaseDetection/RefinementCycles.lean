import PhaseDetection.RefinementBasic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Realizing column constraints by the second permutation

The argument is constructive at the level of permutations: insert a new
index either as a singleton cycle or immediately next to a representative
of the same value. Only the second readout copy needs to change.
-/

namespace PhaseDetection.Refinement

section Fibers

variable {I D : Type*}

/-- The fibers over a finite subset are the cycles of a permutation
fixing all remaining indices. Constancy of an arbitrary test function
on the cycles is the only orbit property we need. -/
private theorem cycles_on (f : I → D) (s : Finset I) :
    ∃ σ : Equiv.Perm I, (∀ i, i ∉ s → σ i = i) ∧
      (∀ i, f (σ i) = f i) ∧
      ∀ g : I → D, (∀ i, g (σ i) = g i) →
        ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a = g b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, fix, pres, full⟩ := ih
    by_cases occurs : ∃ j ∈ s, f i = f j
    · obtain ⟨j, hj, he⟩ := occurs
      refine ⟨σ.trans (Equiv.swap i j), ?_, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_insert, not_or] at ha
        rw [Equiv.trans_apply, fix a ha.2]
        exact Equiv.swap_apply_of_ne_of_ne ha.1 (by rintro rfl; exact ha.2 hj)
      · intro a
        rw [Equiv.trans_apply, Equiv.swap_apply_def, ← pres a]
        split_ifs with h h
        · rw [h, he]
        · rw [h, he]
        · rfl
      · intro g hg
        have hij : g j = g i := by
          simpa only [Equiv.trans_apply, fix i hi, Equiv.swap_apply_left] using hg i
        have rest : ∀ a, g (σ a) = g a := by
          intro a
          have h := hg a
          rw [Equiv.trans_apply, Equiv.swap_apply_def] at h
          split_ifs at h with ea ea
          · rw [ea, ← hij, h]
          · rw [ea, hij, h]
          · exact h
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact hij.symm.trans (full g rest j hj _ hb' (he.symm.trans hab))
        · exact (full g rest _ ha' j hj (hab.trans he)).trans hij
        · exact full g rest _ ha' _ hb' hab
    · refine ⟨σ, fun a ha => fix a (fun h => ha (Finset.mem_insert_of_mem h)), pres, ?_⟩
      intro g hg a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (occurs ⟨_, hb', hab⟩).elim
      · exact (occurs ⟨_, ha', hab.symm⟩).elim
      · exact full g hg _ ha' _ hb' hab

/-- A single permutation enforces all equalities within the fibers of a
specified column, without imposing any equality between different fibers. -/
theorem cycles_of_values [Fintype I] (f : I → D) :
    ∃ σ : Equiv.Perm I, ∀ g : I → D,
      (∀ i, g (σ i) = g i) ↔ (∀ a b, f a = f b → g a = g b) := by
  obtain ⟨σ, _, pres, full⟩ := cycles_on f Finset.univ
  exact ⟨σ, fun g =>
    ⟨fun hg a b => full g hg a (Finset.mem_univ a) b (Finset.mem_univ b),
     fun h i => h _ _ (pres i)⟩⟩

end Fibers

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I} {X Y : I → V}

/-- Paper, step 1. Fix the primary permutation and enforce the exact list
of column equalities of a witness. Matched pairs can have extra equalities. -/
theorem refine_columns [Fintype I] (hm : Match L π τ X Y) :
    ∃ ρ : J → Equiv.Perm I, ∀ U W : I → V,
      Match L π ρ U W ↔
        Match L π τ U W ∧
        ∀ j a b, L j (X a) = L j (X b) → L j (U a) = L j (U b) := by
  choose σ hs using fun j => cycles_of_values (fun i => L j (X i))
  refine ⟨fun j => (π j).trans (σ j), ?_⟩
  intro U W
  constructor
  · intro h
    have eqs : ∀ j a b, L j (X a) = L j (X b) → L j (U a) = L j (U b) := by
      intro j
      apply (hs j (fun i => L j (U i))).mp
      intro a
      obtain ⟨i, rfl⟩ := (π j).surjective a
      exact (h j i).2.symm.trans (h j i).1
    refine ⟨fun j i => ⟨(h j i).1, ?_⟩, eqs⟩
    exact (h j i).1.trans (eqs j _ _ ((hm j i).1.symm.trans (hm j i).2))
  · rintro ⟨h, eqs⟩ j i
    have hp := (hs j (fun i => L j (U i))).mpr (eqs j) (π j i)
    exact ⟨(h j i).1, (h j i).1.trans hp.symm⟩

end PhaseDetection.Refinement
