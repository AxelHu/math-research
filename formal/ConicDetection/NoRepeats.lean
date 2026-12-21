import ConicDetection.Frequency

/-!
# A common row and a repeated row near maximum length

Once the number of sites exceeds (m-1)r, there is no common row in a
detecting pair. If a second solution of the same system has a repeated
row then it is a common translation of the zero tables.
-/

namespace ConicDetection.Near

open Finset PhaseDetection.Refinement

variable {I J V K : Type*} [Fintype I] [Fintype J] {r : ℕ}

/-- Dropping one member breaks any cover by sets of size at most r. -/
private theorem indispensable (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (s : I → Finset J) (hs : ∀ i, #(s i) ≤ r) (a : I)
    (h : ∀ t, ∃ i, i ≠ a ∧ t ∈ s i) : False := by
  classical
  have cover : univ ⊆ (univ.erase a).biUnion s := by
    intro t _
    obtain ⟨i,hi,ht⟩ := h t
    exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, ht⟩
  have small := card_biUnion_le_card_mul (univ.erase a) s r (fun i _ => hs i)
  have hb := (card_le_card cover).trans small
  rw [card_univ, card_erase_of_mem (mem_univ a), card_univ] at hb
  exact hn.not_ge hb

variable [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {X Y U W : I → V} {E : Type*} [AddCommMonoid E] {f : V → E}

omit [Fintype I] [Fintype J] [DecidableEq K] in
/-- Reroute a matched column so that the two equal words are paired. -/
private theorem paired (hm : Match L π τ X Y) {a b : I} (he : X a = Y b) (t : J) :
    ∃ σ : Equiv.Perm I, σ b = a ∧ ∀ j, L t (Y j) = L t (X (σ j)) := by
  classical
  refine ⟨(π t).trans (Equiv.swap (π t b) a), by simp, ?_⟩
  intro j
  rw [(hm t j).1, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs with h h'
  · rw [h, ← (hm t b).1, he]
  · rw [h', he, (hm t b).1]
  · rfl

theorem disjoint (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (hm : Match L π τ X Y) (hd : (∑ i, f (X i)) ≠ ∑ i, f (Y i)) (a b : I) : X a ≠ Y b := by
  classical
  intro he
  obtain ⟨x,hx⟩ := exists_surplus X Y f hd
  let s : I → Finset J := fun i => if Y i = x then ∅ else hits L (Y i) x
  have hs (i : I) : #(s i) ≤ r := by
    by_cases h : Y i = x
    · simp [s,h]
    · simpa [s,h] using hL (Y i) x h
  apply indispensable hn s hs b
  intro t
  obtain ⟨σ,hb,hσ⟩ := paired hm he t
  by_contra! h
  apply hx.not_ge
  apply card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
  intro i hi
  have hi' := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hne
  have hdiff : σ.symm i ≠ b := by
    intro hbi
    have hia : i = a := (σ.symm_apply_eq.mp hbi).trans hb
    exact hne (by rw [hbi, ← he, ← hia, hi'])
  apply h (σ.symm i) hdiff
  simp only [s, if_neg hne, mem_hits]
  rw [hσ, Equiv.apply_symm_apply, hi']

/-- Equality of two left rows of a second solution forces that solution
to have a single value in both tables. -/
theorem repeated (hL : Agreement L r) (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (hsep : r < Fintype.card J) (hm : Match L π τ X Y) (hd : (∑ i, f (X i)) ≠ ∑ i, f (Y i))
    (hw : Match L π τ U W) {a b : I} (hab : a ≠ b) (he : U a = U b) :
    ∃ v, (∀ i, U i = v) ∧ ∀ i, W i = v := by
  classical
  have hy (j : I) : W j = U a := by
    by_contra hne
    let s : I → Finset J := fun i =>
      if W j = U i then hits L (Y j) (X i) else hits L (W j) (U i)
    have hs (i : I) : #(s i) ≤ r := by
      unfold s
      split_ifs with hi
      · exact hL _ _ (disjoint hL hn hm hd i j).symm
      · exact hL _ _ hi
    have eq : s a = s b := by simp [s, ← he, hne]
    apply indispensable hn s hs a
    intro t
    have ht : t ∈ s (π t j) := by
      unfold s
      split_ifs
      · exact mem_hits.mpr (hm t j).1
      · exact mem_hits.mpr (hw t j).1
    by_cases h : π t j = a
    · rw [h, eq] at ht
      exact ⟨b, hab.symm, ht⟩
    · exact ⟨_, h, ht⟩
  refine ⟨U a, fun i => hL.separates hsep _ _ (fun t => ?_), hy⟩
  have h := (hw t ((π t).symm i)).1
  rw [Equiv.apply_symm_apply, hy] at h
  exact h.symm

end ConicDetection.Near
