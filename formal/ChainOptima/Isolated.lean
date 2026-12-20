import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Basic

/-! An isolated maximum for weighted finite sets.
In addition to attainment, one finite set contains every maximizer. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {P Q : Set (Finset α)} {w : α → ℝ}

def Isolated (P : Set (Finset α)) (w : α → ℝ) : Prop :=
  ∃ T ∈ P, ∃ (F : Finset α) (ε : ℝ), 0 < ε ∧
    ∀ U ∈ P, (∑ x ∈ T, w x) < (∑ x ∈ U, w x) + ε →
      (∑ x ∈ U, w x) = (∑ x ∈ T, w x) ∧ U ⊆ F

theorem isolated_le {T U : Finset α} {ε : ℝ} (he : 0 < ε)
    (h : (∑ x ∈ T, w x) < (∑ x ∈ U, w x) + ε →
         (∑ x ∈ U, w x) = (∑ x ∈ T, w x)) :
    (∑ x ∈ U, w x) ≤ (∑ x ∈ T, w x) := by
  by_contra! h'
  exact h'.ne' (h (by linarith only [he,h']))

theorem Isolated.singleton (T : Finset α) (w : α → ℝ) : Isolated {T} w := by
  refine ⟨T,rfl,T,1,one_pos,?_⟩
  rintro U rfl _
  exact ⟨rfl,Finset.Subset.refl _⟩

theorem Isolated.union (h : Isolated P w) (h' : Isolated Q w) : Isolated (P ∪ Q) w := by
  obtain ⟨T,hT,F,e,he,ht⟩ := h
  obtain ⟨U,hU,G,f,hf,hu⟩ := h'
  rcases lt_trichotomy (∑ x ∈ T, w x) (∑ x ∈ U, w x) with hl|hl|hl
  · refine ⟨U,Or.inr hU,G,min f ((∑ x ∈ U, w x)-(∑ x ∈ T, w x)),
      lt_min hf (sub_pos.mpr hl),?_⟩
    rintro V (hv|hv) hv'
    · have hm := isolated_le he (fun hh => (ht _ hv hh).1)
      have hh := hv'.trans_le (add_le_add le_rfl (min_le_right _ _))
      linarith only [hm,hh]
    exact hu _ hv (hv'.trans_le (add_le_add le_rfl (min_le_left _ _)))
  · refine ⟨T,Or.inl hT,F ∪ G,min e f,lt_min he hf,?_⟩
    rintro V (hv|hv) hv'
    · obtain ⟨hh,hs⟩ := ht _ hv (hv'.trans_le (add_le_add le_rfl (min_le_left _ _)))
      exact ⟨hh,hs.trans Finset.subset_union_left⟩
    rw [hl] at hv'
    obtain ⟨hh,hs⟩ := hu _ hv (hv'.trans_le (add_le_add le_rfl (min_le_right _ _)))
    exact ⟨hh.trans hl.symm,hs.trans Finset.subset_union_right⟩
  refine ⟨T,Or.inl hT,F,min e ((∑ x ∈ T, w x)-(∑ x ∈ U, w x)),
    lt_min he (sub_pos.mpr hl),?_⟩
  rintro V (hv|hv) hv'
  · exact ht _ hv (hv'.trans_le (add_le_add le_rfl (min_le_left _ _)))
  have hm := isolated_le hf (fun hh => (hu _ hv hh).1)
  have hh := hv'.trans_le (add_le_add le_rfl (min_le_right _ _))
  linarith only [hm,hh]

theorem Isolated.extend (h : Isolated Q w) (hsub : Q ⊆ P) {T : Finset α} (hT : T ∈ Q)
    {b : ℝ} (hb : b < ∑ x ∈ T, w x)
    (hhi : ∀ U ∈ P, b < ∑ x ∈ U, w x → U ∈ Q) : Isolated P w := by
  obtain ⟨V,hV,F,e,he,hv⟩ := h
  have hm := isolated_le he (fun hh => (hv _ hT hh).1)
  refine ⟨V,hsub hV,F,min e ((∑ x ∈ T, w x)-b),lt_min he (sub_pos.mpr hb),?_⟩
  intro U hU h'
  have hh := h'.trans_le (add_le_add le_rfl (min_le_right _ _))
  exact hv U (hhi U hU (by linarith only [hm,hh]))
    (h'.trans_le (add_le_add le_rfl (min_le_left _ _)))

end ChainOptima
