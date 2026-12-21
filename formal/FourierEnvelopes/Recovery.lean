import FourierEnvelopes.Pinned
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Two disjoint projections that retain the assignment

Within a fixed family of ratios, equality at either of two linked
vertices forces equality at the other. A vertex joined to two neighbours
can be dropped while retaining two disjoint injective projections.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {J A : Type*} [DecidableEq J]

def Recovers (X : Finset (J → A)) (s : Finset J) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ i ∈ s, x i = y i) → x = y

def Linked (X : Finset (J → A)) (i j : J) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x i = y i ↔ x j = y j

variable {X : Finset (J → A)} {s : Finset J}

omit [DecidableEq J] in
theorem Linked.symm {i j : J} (h : Linked X i j) : Linked X j i :=
  fun x hx y hy => (h x hx y hy).symm

omit [DecidableEq J] in
theorem Linked.trans {i j k : J} (h : Linked X i j) (g : Linked X j k) :
    Linked X i k := fun x hx y hy => (h x hx y hy).trans (g x hx y hy)

theorem Recovers.erase {i j : J} (h : Recovers X s) (e : Linked X i j)
    (hj : j ∈ s) (hne : i ≠ j) : Recovers X (s.erase i) := by
  intro x hx y hy hxy
  apply h x hx y hy
  intro k hk
  by_cases hki : k = i
  · subst k
    exact (e x hx y hy).mpr (hxy j (mem_erase.mpr ⟨hne.symm, hj⟩))
  · exact hxy k (mem_erase.mpr ⟨hki, hk⟩)

theorem two_projections (h : Recovers X s)
    (hN : ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Linked X i j) :
    ∃ r ⊆ s, Recovers X r ∧ Recovers X (s \ r) := by
  let T := s.powerset.filter (Recovers X)
  have hs : s ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image card ⟨_, hs⟩
  obtain ⟨hrs, hrX⟩ := mem_filter.mp hr
  have hsub := mem_powerset.mp hrs
  refine ⟨r, hsub, hrX, ?_⟩
  intro x hx y hy hxy
  apply hrX x hx y hy
  intro i hi
  obtain ⟨j, hj, hij, hlink⟩ := hN i (hsub hi)
  have hjr : j ∉ r := by
    intro hjr
    have ht : r.erase i ∈ T :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),
        hrX.erase hlink hjr hij⟩
    exact (not_lt_of_ge (hmin _ ht)) (card_erase_lt_of_mem hi)
  exact (hlink x hx y hy).mpr (hxy j (mem_sdiff.mpr ⟨hj, hjr⟩))

theorem spare_vertex (h : Recovers X s)
    (hN : ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Linked X i j)
    {t u v : J} (hu : u ∈ s) (hv : v ∈ s) (htu : t ≠ u)
    (htv : t ≠ v) (huv : u ≠ v) (htu' : Linked X t u) (htv' : Linked X t v) :
    ∃ r ⊆ s.erase t, Recovers X r ∧ Recovers X (s.erase t \ r) := by
  apply two_projections (h.erase htu' hu htu)
  intro i hi
  obtain ⟨hit, his⟩ := mem_erase.mp hi
  obtain ⟨j, hj, hij, hlink⟩ := hN i his
  by_cases hjt : j = t
  · subst j
    by_cases hiu : i = u
    · subst i
      exact ⟨v, mem_erase.mpr ⟨htv.symm, hv⟩, huv, hlink.trans htv'⟩
    · exact ⟨u, mem_erase.mpr ⟨htu.symm, hu⟩, hiu, hlink.trans htu'⟩
  · exact ⟨j, mem_erase.mpr ⟨hjt, hj⟩, hij, hlink⟩

end
end FourierEnvelopes
