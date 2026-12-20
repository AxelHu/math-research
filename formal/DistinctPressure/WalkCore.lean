import DistinctPressure.WalkDelete

/-!
# A branching induced core from the edge surplus alone
-/

noncomputable section
namespace DistinctPressure.Nonbacktracking.Graph
open Finset
open scoped Classical

variable {V E S : Type*} {G : Graph V E S} {T : Finset V}

structure Core (G : Graph V E S) (T : Finset V) : Prop where
  vertices : T.Nonempty
  minimum : ∀ x ∈ T, 2 ≤ G.degree T x
  branching : ∀ a ∈ G.induced T, 3 ≤ G.degree T (G.src a) ∨ 3 ≤ G.degree T (G.dst a)

lemma core_of_minimal (hd : G.dense T) (hmin : ∀ U, G.dense U → T.card ≤ U.card) :
    G.Core T := by
  refine ⟨hd.nonempty, ?_, ?_⟩
  · intro x hx
    have h := cost hd hmin (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [card_singleton, hits_singleton] at h
    unfold degree
    omega
  intro e he
  obtain ⟨_, hx, hy⟩ := mem_induced.mp he
  by_cases hlo : G.src e = G.dst e
  · have hl : G.dst e ∈ ({G.src e} : Finset V) := mem_singleton.mpr hlo.symm
    have hi := two_internal he (mem_singleton_self (G.src e)) hl
    have h := cost hd hmin (singleton_subset_iff.mpr hx) (singleton_nonempty (G.src e))
    rw [card_singleton, hits_singleton] at h
    left
    unfold degree
    omega
  have hs : ({G.src e, G.dst e} : Finset V) ⊆ T :=
    insert_subset hx (singleton_subset_iff.mpr hy)
  have hi := two_internal he (mem_insert_self (G.src e) {G.dst e})
    (mem_insert_of_mem (mem_singleton_self (G.dst e)))
  have h := cost hd hmin hs (insert_nonempty _ _)
  rw [card_pair hlo, hits_pair] at h
  have hu := card_union_le (G.star T (G.src e)) (G.star T (G.dst e))
  unfold degree
  omega

theorem core [Fintype V] (hd : 3 * Fintype.card V < G.darts.card) :
    ∃ T, G.dense T ∧ G.Core T := by
  obtain ⟨T, ht, hm⟩ := minimal hd
  exact ⟨T, ht, core_of_minimal ht hm⟩

end DistinctPressure.Nonbacktracking.Graph
