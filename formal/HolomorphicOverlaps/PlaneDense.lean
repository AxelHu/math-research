import HolomorphicOverlaps.PlaneOriented

/-!
# Matched mass forces branching every second step in an induced subgraph

The subgraph may be arbitrarily large. The maximum spacing between
consecutive branching vertices is independent of that size.
-/

noncomputable section
namespace HolomorphicOverlaps.Ports
open AnalyticOverlaps.Guard DistinctPressure.Nonbacktracking Finset
open scoped Classical

variable {I κ : Type*} [Fintype I] {b : κ → κ} {u : Bool → κ}
  (h : Ports b u) (F : κ → PartialEquiv I I)

lemma induced (T : Finset I) :
    (h.oriented F).induced T =
      univ ×ˢ AnalyticOverlaps.Guard.interior Prod.snd (destination (F ∘ u))
        (arrows (F ∘ u)) T := by
  ext ⟨j, i, x⟩
  cases j <;> simp [Graph.mem_induced, oriented, origin, Graph.dst, reverse,
    AnalyticOverlaps.Guard.interior, destination, and_comm, and_left_comm]

theorem heavy {w : I → ℝ} (hw : ∀ y, 0 ≤ w y) (h₁ : ∑ y, w y = 1)
    (hl : ∀ s, loss (F (u s)) w w ≤ 1/10) :
    ∃ T, (h.oriented F).Core T := by
  have hd : 3 * (∑ y, w y) <
      2 * ∑ e ∈ arrows (F ∘ u), min (w e.2) (w (destination (F ∘ u) e)) := by
    rw [arrow_weight]
    have h₀ := hl false
    have ht := hl true
    unfold loss at h₀ ht
    simp only [Function.comp_apply]
    linarith
  obtain ⟨S, hs⟩ := dense_of_weights Prod.snd (destination (F ∘ u)) _ hw hd
  let g := h.oriented F
  have hS : g.dense S := by
    unfold Graph.dense g
    rw [h.induced F, card_product, card_univ, Fintype.card_bool]
    exact hs
  let good := (univ : Finset I).powerset.filter g.dense
  have hm (T : Finset I) (ht : g.dense T) : T ∈ good :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht⟩
  obtain ⟨T, ht, hmin⟩ := good.exists_min_image Finset.card ⟨S, hm S hS⟩
  exact ⟨T, Graph.core_of_minimal (mem_filter.mp ht).2
    (fun U hu => hmin U (hm U hu))⟩

end HolomorphicOverlaps.Ports
