import ChainSpectra.Vertices
import Mathlib.Data.Set.Card

/-! Every chain of the last order survives at the last level.
No finiteness assumption on the test set is needed. -/

open Set Order
namespace ChainSpectra

universe u
variable {I : Type*} [PartialOrder I] {a : Ordinal.{u}} {s : Set I}

theorem edge_least (hf : s.Finite) (hn : s.Nonempty) (hv : s ⊆ vertices I a)
    (hs : IsChain (edge a) s) : ∃ x ∈ s, ∀ y ∈ s, edge a x y := by
  obtain ⟨x,hx⟩ := hf.exists_minimal hn
  refine ⟨x,hx.1,?_⟩
  intro y hy
  by_cases hxy : x = y
  · subst y
    exact edge_refl (hv hx.1)
  rcases hs hx.1 hy hxy with h | h
  · exact h
  · exact (hxy (le_antisymm (hx.le_of_le hy h.1) h.1)).elim

theorem level_of_edges (he : tower (chains I) (succ a) = ∅)
    (hn : (tower (chains I) a).Nonempty) (hv : s ⊆ vertices I a)
    (hs : IsChain (edge a) s) : s ∈ tower (chains I) a := by
  have hf : s.Finite := (vertices_finite he).subset hv
  induction s using (measure Set.ncard).wf.induction with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hne
    · obtain ⟨t,ht⟩ := hn
      exact hereditary_level I a ht (h0 ▸ empty_subset _)
    obtain ⟨x,hx,hmin⟩ := edge_least hf hne hv hs
    let t := s \ {x}
    have ht : t ⊆ s := diff_subset
    rcases t.eq_empty_or_nonempty with hem | htne
    · exact hereditary_level I a (hv hx) (diff_eq_empty.mp hem)
    obtain ⟨y,hy,hymin⟩ := edge_least (hf.subset ht) htne (ht.trans hv) (hs.mono ht)
    have hlt := ncard_lt_ncard (ssubset_iff_of_subset ht |>.mpr
      ⟨x,hx,fun h => h.2 rfl⟩) hf
    have hr := ih t hlt (ht.trans hv) (hs.mono ht) (hf.subset ht)
    have hxy := hmin y (ht hy)
    have hg := last_splice he hxy.2 hr (show y ∈ ({x,y} : Set I) from .inr rfl) hy
    apply hereditary_level I a hg
    intro i hi
    by_cases hix : i = x
    · subst i
      exact .inl ⟨hxy.1,.inl rfl⟩
    have hit : i ∈ t := ⟨hi,hix⟩
    by_cases hiy : i ≤ y
    · exact .inl ⟨hiy,.inr (le_antisymm hiy (hymin i hit).1)⟩
    exact .inr ⟨hiy,hit⟩

theorem last_order (he : tower (chains I) (succ a) = ∅)
    (hn : (tower (chains I) a).Nonempty) :
    s ∈ tower (chains I) a ↔ s ⊆ vertices I a ∧ IsChain (edge a) s := by
  refine ⟨?_,fun h => level_of_edges he hn h.1 h.2⟩
  intro hs
  have hh := hereditary_level I a
  refine ⟨fun _ hi => hh hs (singleton_subset_iff.mpr hi),?_⟩
  intro x hx y hy hne
  have ht : s ∈ chains I := tower_subset _ _ hs
  rcases ht hx hy hne with h | h
  · exact .inl ⟨h,hh hs (insert_subset hx (singleton_subset_iff.mpr hy))⟩
  · exact .inr ⟨h,hh hs (insert_subset hy (singleton_subset_iff.mpr hx))⟩

end ChainSpectra
