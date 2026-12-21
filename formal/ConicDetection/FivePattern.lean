import ConicDetection.FiveLabels

/-!
# Labelled patterns on five sites

Extend the first family by assigning the missing permutation to the
extra label none. There are then four choices for the second family.
-/

namespace ConicDetection.Three

open Equiv.Perm

variable {J : Type*} {π τ : J → S3}

/-- The two families agree everywhere, or differ at one site where a
permutation of opposite sign unused by the first family is substituted. -/
def FivePattern (π τ : J → S3) : Prop :=
  Function.Injective π ∧ (τ = π ∨ ∃ t : J, (∀ j, π j ≠ τ t) ∧
    sign (π t) ≠ sign (τ t) ∧ ∀ j, j ≠ t → τ j = π j)

namespace Five

abbrev Labeling (J : Type*) := Option J ≃ S3

def firstPerm (e : Labeling J) (j : J) : S3 := e (some j)

def secondPerm (e : Labeling J) : Option (Fin 3) → J → S3
  | none => firstPerm e
  | some i => fun j =>
      if firstPerm e j = opposite (e none) i then e none else firstPerm e j

theorem secondPerm_some (e : Labeling J) (i : Fin 3) (j : J) :
    secondPerm e (some i) j =
      if firstPerm e j = opposite (e none) i then e none else firstPerm e j := rfl

theorem firstPerm_injective (e : Labeling J) : Function.Injective (firstPerm e) :=
  e.injective.comp (Option.some_injective J)

theorem firstPerm_ne (e : Labeling J) (j : J) : firstPerm e j ≠ e none :=
  e.injective.ne (by simp : some j ≠ none)

theorem firstPerm_missing (e : Labeling J) {σ : S3} (h : ∀ j, firstPerm e j ≠ σ) :
    e none = σ := by
  obtain ⟨_|j,rfl⟩ := e.surjective σ
  · rfl
  · exact (h j rfl).elim

theorem firstPerm_determines : Function.Injective (firstPerm (J := J)) := by
  intro e f he
  apply Equiv.ext
  rintro (_|j)
  · apply firstPerm_missing e
    rw [he]
    exact firstPerm_ne f
  · exact congrFun he j

theorem exists_labeling [Fintype J] (hn : Fintype.card J = 5)
    (hπ : Function.Injective π) : ∃ e : Labeling J, firstPerm e = π := by
  classical
  have hm : ¬ Function.Surjective π := by
    intro hs
    have hc := Fintype.card_le_of_surjective π hs
    rw [hn, Fintype.card_perm, Fintype.card_fin] at hc
    exact (by decide : ¬ (Nat.factorial 3 ≤ 5)) hc
  unfold Function.Surjective at hm
  push Not at hm
  obtain ⟨σ,hσ⟩ := hm
  let f : Option J → S3
    | none => σ
    | some j => π j
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro (_|i) (_|j) h
      · rfl
      · exact (hσ j h.symm).elim
      · exact (hσ i h).elim
      · exact congrArg some (hπ h)
    · rw [Fintype.card_option, hn, Fintype.card_perm, Fintype.card_fin]
      decide
  exact ⟨Equiv.ofBijective f hf,rfl⟩

theorem changed_site (e : Labeling J) (i : Fin 3) :
    ∃ t, firstPerm e t = opposite (e none) i := by
  obtain ⟨_|t,h⟩ := e.surjective (opposite (e none) i)
  · exact (opposite_sign (e none) i (congrArg sign h.symm)).elim
  · exact ⟨t,h⟩

theorem second_some_ne (e : Labeling J) (i : Fin 3) :
    secondPerm e (some i) ≠ firstPerm e := by
  obtain ⟨t,ht⟩ := changed_site e i
  intro h
  have h' := congrFun h t
  rw [secondPerm_some, if_pos ht] at h'
  exact firstPerm_ne e t h'.symm

theorem secondPerm_injective (e : Labeling J) : Function.Injective (secondPerm e) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (second_some_ne e j h.symm).elim
  · exact (second_some_ne e i h).elim
  · obtain ⟨t,ht⟩ := changed_site e i
    by_cases hj : firstPerm e t = opposite (e none) j
    · exact congrArg some (opposite_injective _ (ht.symm.trans hj))
    · have h' := congrFun h t
      rw [secondPerm_some, secondPerm_some, if_pos ht, if_neg hj] at h'
      exact (firstPerm_ne e t h'.symm).elim

/-- The missing permutation can be placed at a site of the opposite
sign, giving two internally distinct triples. -/
theorem shared_site (e : Labeling J) (q : Option (Fin 3)) :
    ∃ t, sign (firstPerm e t) ≠ sign (e none) ∧
      ∀ j, secondPerm e q j = firstPerm e j ∨ (j = t ∧ secondPerm e q j = e none) := by
  obtain ⟨t,ht⟩ := changed_site e (q.getD 0)
  refine ⟨t, ht ▸ ?_, ?_⟩
  · exact opposite_sign _ _
  · intro j
    cases q with
    | none => exact .inl rfl
    | some i =>
      change firstPerm e t = opposite (e none) i at ht
      rw [secondPerm_some]
      split
      next hj => exact .inr ⟨firstPerm_injective e (hj.trans ht.symm), rfl⟩
      next => exact .inl rfl

theorem of_pattern [Fintype J] (hn : Fintype.card J = 5) (h : FivePattern π τ) :
    ∃ (e : Labeling J) (q : Option (Fin 3)), firstPerm e = π ∧ secondPerm e q = τ := by
  obtain ⟨e,rfl⟩ := exists_labeling hn h.1
  rcases h.2 with rfl | ⟨t,hm,hs,hr⟩
  · exact ⟨e,none,rfl,rfl⟩
  · have he := firstPerm_missing e hm
    rw [← he] at hs
    obtain ⟨i,hi⟩ := opposite_exhaust hs
    refine ⟨e,some i,rfl,?_⟩
    funext j
    rw [secondPerm_some,hi]
    by_cases h : j = t
    · subst j
      exact (if_pos rfl).trans he
    · rw [if_neg ((firstPerm_injective e).ne h), hr j h]

end Five

end ConicDetection.Three
