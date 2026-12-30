module

public import OrderedPhases.Truncate
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Producing covers

With two-column surjectivity, a distinct position per other column is
always enough. General linear covers may be shorter and need not consist
of singletons.
-/

namespace OrderedPhases

variable {X J D : Type*} (L : J → X → D) (b : D)

theorem cover_of_list {n : ℕ}
    (he : ∀ j, Isolates L b j ∅)
    (h : ∀ j, ∃ sets : List (Set J), sets.length ≤ n+2 ∧
      (∀ S ∈ sets, Isolates L b j S) ∧ ∀ k, k ≠ j → k ∈ unionOf sets) :
    Cover L b n := by
  intro j
  obtain ⟨sets,hlen,hset,hk⟩ := h j
  match sets with
  | [] =>
    exact ⟨∅,∅,[],Nat.zero_le _,he j,he j,by simp,by simpa [unionOf] using hk⟩
  | [S] =>
    exact ⟨S,∅,[],Nat.zero_le _,hset S (by simp),he j,by simp,by simpa [unionOf] using hk⟩
  | S :: T :: sets =>
    simp only [List.length_cons] at hlen
    exact ⟨S,T,sets,by omega,hset S (by simp),hset T (by simp),
      fun u hu => hset u (by simp [hu]),hk⟩

theorem singleton_cover [Fintype J] (he : ∀ j, Isolates L b j ∅)
    (h : ∀ j k, j ≠ k → Isolates L b j {k}) : Cover L b (Fintype.card J - 3) := by
  classical
  apply cover_of_list L b he
  intro j
  let rest := (Finset.univ : Finset J).erase j
  refine ⟨rest.toList.map (fun k => ({k} : Set J)),?_,?_,?_⟩
  · simp only [List.length_map,Finset.length_toList,rest,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
    omega
  · intro S hS
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hS
    exact h j k (Ne.symm (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1)
  intro k hk
  exact ⟨{k},List.mem_map.mpr ⟨k,by simp [rest,hk],rfl⟩,Set.mem_singleton k⟩

section Linear

variable {F : Type*} [Field F] [AddCommGroup X] [Module F X]
  (A : J → X →ₗ[F] F)

def readout : J → X → F := fun j => A j

theorem isolate_of_span [Finite J] {j : J} {S : Set J}
    (h : A j ∉ Submodule.span F (A '' S)) : Isolates (readout A) 0 j S := by
  have he : ∃ x, A j x ≠ 0 ∧ ∀ k ∈ S, A k x = 0 := by
    by_contra hn
    apply h
    rw [Set.image_eq_range]
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    by_contra hz
    exact hn ⟨x,hz,fun k hk => (Submodule.mem_iInf _).mp hx ⟨k,hk⟩⟩
  obtain ⟨x,hx,hz⟩ := he
  intro a
  exact ⟨(a / A j x) • x,by simp [readout,div_mul_cancel₀ _ hx],
    fun k hk => by simp [readout,hz k hk]⟩

theorem linear_cover [Fintype J] (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : F, t • A k ≠ A j) :
    Cover (readout A) 0 (Fintype.card J - 3) := by
  apply singleton_cover
  · intro j
    apply isolate_of_span
    simpa using hn j
  intro j k hjk
  apply isolate_of_span
  rw [Set.image_singleton,Submodule.mem_span_singleton]
  exact fun ⟨t,ht⟩ => hp j k hjk t ht

end Linear

end OrderedPhases
