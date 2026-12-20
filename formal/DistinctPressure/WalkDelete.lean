import DistinctPressure.WalkGraph

/-!
# Exact accounting for deleting vertices

The two orientations of any internal edge are counted twice in the
preliminary estimate. Keeping both corrections also handles loops.
-/

noncomputable section
namespace DistinctPressure.Nonbacktracking.Graph
open Finset
open scoped Classical

variable {V E S : Type*} {G : Graph V E S} {T X : Finset V} {x y : V} {a : E}

def internal (G : Graph V E S) (T X : Finset V) :=
  G.hits T X ∩ (G.hits T X).image G.rev

lemma covering (G : Graph V E S) (T X : Finset V) :
    G.induced T ⊆ G.induced (T \ X) ∪ (G.hits T X ∪ (G.hits T X).image G.rev) := by
  intro e he
  by_cases hs : G.src e ∈ X
  · exact mem_union_right _ (mem_union_left _ (mem_hits.mpr ⟨he, hs⟩))
  by_cases ht : G.dst e ∈ X
  · exact mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨G.rev e, mem_hits.mpr ⟨rev_mem he, ht⟩, G.reverse e⟩))
  obtain ⟨he, hu, hv⟩ := mem_induced.mp he
  exact mem_union_left _ (mem_induced.mpr ⟨he, mem_sdiff.mpr ⟨hu, hs⟩, mem_sdiff.mpr ⟨hv, ht⟩⟩)

theorem deletion (G : Graph V E S) (T X : Finset V) :
    (G.induced T).card + (G.internal T X).card ≤
      (G.induced (T \ X)).card + 2 * (G.hits T X).card := by
  have hc := (card_le_card (G.covering T X)).trans (card_union_le _ _)
  have hi : ((G.hits T X).image G.rev).card ≤ (G.hits T X).card := card_image_le
  have he := card_union_add_card_inter (G.hits T X) ((G.hits T X).image G.rev)
  unfold internal
  omega

theorem cost (hd : G.dense T) (hmin : ∀ U, G.dense U → T.card ≤ U.card)
    (hx : X ⊆ T) (hne : X.Nonempty) :
    3 * X.card + (G.internal T X).card < 2 * (G.hits T X).card := by
  have hcard := card_sdiff_add_card_eq_card hx
  have hp := card_pos.mpr hne
  have hs : ¬ G.dense (T \ X) := fun hu => (show (T \ X).card < T.card by omega).not_ge
    (hmin _ hu)
  unfold dense at hd hs
  have h := G.deletion T X
  omega

lemma two_internal (ha : a ∈ G.induced T) (hx : G.src a ∈ X) (hy : G.dst a ∈ X) :
    2 ≤ (G.internal T X).card := by
  have h₁ := mem_hits.mpr ⟨ha, hx⟩
  have h₂ := mem_hits.mpr ⟨rev_mem ha, show G.src (G.rev a) ∈ X from hy⟩
  have hm : ({G.rev a, a} : Finset E) ⊆ G.internal T X := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact mem_inter.mpr ⟨h₂, mem_image_of_mem _ h₁⟩
    have he' : e = a := mem_singleton.mp he
    subst e
    exact mem_inter.mpr ⟨h₁, mem_image.mpr ⟨G.rev a, h₂, G.reverse _⟩⟩
  simpa only [card_pair (rev_ne (mem_induced.mp ha).1)] using card_le_card hm

lemma hits_singleton (G : Graph V E S) (T : Finset V) (x : V) :
    G.hits T {x} = G.star T x := by
  ext a
  simp only [mem_hits, mem_star, mem_singleton]

lemma hits_pair (G : Graph V E S) (T : Finset V) (x y : V) :
    G.hits T {x, y} = G.star T x ∪ G.star T y := by
  ext a
  simp only [mem_hits, mem_star, mem_insert, mem_singleton, mem_union, and_or_left]

end DistinctPressure.Nonbacktracking.Graph
