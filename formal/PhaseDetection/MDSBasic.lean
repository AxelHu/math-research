import PhaseDetection.GlueKernel
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Readouts at the MDS length

The family has 2d-1 columns. Projection onto any d columns is bijective.
Every nonzero vector has at most d-1 zero readouts, so two nonzero
vectors must share a nonzero coordinate.
-/

namespace PhaseDetection.MDS

open Glue Refinement Finset

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable {L : J → V →ₗ[F] F} {d : ℕ}

/-- The length and the information-set property. The size identity avoids
truncated subtraction, and in particular excludes d = 0. -/
structure Full (L : J → V →ₗ[F] F) (d : ℕ) : Prop where
  size : Fintype.card J + 1 = 2 * d
  project : ∀ S : Finset J, S.card = d →
    Function.Bijective (fun x : V => fun j : S => L j.val x)

theorem Full.pos (h : Full L d) : 0 < d := by
  have ht := h.size
  omega

theorem Full.nonempty (h : Full L d) : Nonempty J := by
  rw [← Fintype.card_pos_iff]
  have ht := h.size
  omega

theorem Full.subset (h : Full L d) (A : Finset J) (ha : A.card ≤ d) :
    ∃ S : Finset J, A ⊆ S ∧ S.card = d := by
  have ht := h.size
  obtain ⟨S, h₁, _, h₂⟩ := Finset.exists_subsuperset_card_eq (subset_univ A) ha
    (show d ≤ (univ : Finset J).card by rw [card_univ]; omega)
  exact ⟨S, h₁, h₂⟩

theorem Full.basis_set (h : Full L d) : ∃ S : Finset J, S.card = d := by
  obtain ⟨S, _, hS⟩ := h.subset ∅ (by simp)
  exact ⟨S, hS⟩

theorem Full.inj (h : Full L d) (x y : V) (eq : ∀ j, L j x = L j y) : x = y := by
  obtain ⟨S, hS⟩ := h.basis_set
  exact (h.project S hS).1 (funext fun j => eq j.val)

theorem Full.zero_of_many (h : Full L d) {x : V} (S : Finset J) (hs : d ≤ S.card)
    (hz : ∀ j ∈ S, L j x = 0) : x = 0 := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hs
  apply (h.project T ht).1
  exact funext fun j => (hz j.val (hT j.property)).trans (map_zero _).symm

theorem Full.intersection (h : Full L d) (x y : V)
    (hz : ∀ j, L j x * L j y = 0) : x = 0 ∨ y = 0 := by
  classical
  let S := univ.filter (fun j => L j x = 0)
  by_cases hs : d ≤ S.card
  · exact Or.inl (h.zero_of_many S hs (fun _ hj => (mem_filter.mp hj).2))
  · have ht := h.size
    right
    apply h.zero_of_many Sᶜ (by rw [card_compl]; omega)
    intro j hj
    exact (mul_eq_zero.mp (hz j)).resolve_left
      (fun he => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, he⟩))

/-- Every quadratic form satisfies the disjoint-support condition. -/
theorem Full.hidden (h : Full L d) (Q : QuadraticForm F V) : Hidden L Q := by
  intro x y hz
  rcases h.intersection x y hz with rfl | rfl <;> simp

/-- Two matched rows always agree up to one global row permutation. -/
theorem Full.pair (h : Full L d) {π τ : J → Equiv.Perm (Fin 2)} {X Y : Fin 2 → V}
    (hm : Match L π τ X Y) :
    (Y 0 = X 0 ∧ Y 1 = X 1) ∨ (Y 0 = X 1 ∧ Y 1 = X 0) := by
  have hz (j : J) : L j (Y 0 - X 0) * L j (Y 0 - X 1) = 0 := by
    rw [map_sub, map_sub, (hm j 0).1]
    generalize π j 0 = z
    fin_cases z <;> simp
  have add := hm.sum_eq h.inj
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at add
  rcases h.intersection _ _ hz with he | he
  · have eq := sub_eq_zero.mp he
    rw [eq] at add
    exact Or.inl ⟨eq, (add_left_cancel add).symm⟩
  · have eq := sub_eq_zero.mp he
    rw [eq, add_comm (X 0)] at add
    exact Or.inr ⟨eq, (add_left_cancel add).symm⟩

/-- The lower bound holds for arbitrary row weights in any commutative
additive monoid. -/
theorem Full.small_rows (h : Full L d) {A : Type*} [AddCommMonoid A] (f : V → A)
    {k : ℕ} (hk : k ≤ 2) {π τ : J → Equiv.Perm (Fin k)} {X Y : Fin k → V}
    (hm : Match L π τ X Y) : (∑ i, f (X i)) = ∑ i, f (Y i) := by
  have split : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases split with rfl | rfl | rfl
  · simp
  · have eq := hm.sum_eq h.inj
    simpa using congrArg f eq
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rcases h.pair hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, add_comm]

theorem Full.vanishes_two (h : Full L d) (Q : QuadraticForm F V) : Vanishes L 2 Q := by
  intro _ hk _ _ _ hm
  exact sub_eq_zero.mpr (h.small_rows Q hk hm)

end PhaseDetection.MDS
