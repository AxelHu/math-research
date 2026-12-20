import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-!
# Reversible finite graphs with deterministic outgoing labels

A directed edge is a dart. The endpoints are the sources of the dart
and its reverse. A loop has two distinct darts based at the same
vertex. Different darts may have the same two endpoints.
-/

noncomputable section
namespace DistinctPressure.Nonbacktracking
open Finset
open scoped Classical

structure Graph (V E S : Type*) where
  darts : Finset E
  src : E → V
  rev : E → E
  tag : E → S
  bar : S → S
  label_inverse : Function.Involutive bar
  label_distinct : ∀ s, bar s ≠ s
  reverse : Function.Involutive rev
  paired : ∀ a ∈ darts, rev a ∈ darts
  opposite : ∀ a ∈ darts, tag (rev a) = bar (tag a)
  determined : ∀ a ∈ darts, ∀ b ∈ darts, src a = src b → tag a = tag b → a = b

namespace Graph

variable {V E S : Type*} (G : Graph V E S)

def dst (a : E) : V := G.src (G.rev a)

def induced (T : Finset V) : Finset E := G.darts.filter fun a => G.src a ∈ T ∧ G.dst a ∈ T

def star (T : Finset V) (x : V) : Finset E := (G.induced T).filter fun a => G.src a = x

def degree (T : Finset V) (x : V) : ℕ := (G.star T x).card

def hits (T X : Finset V) : Finset E := (G.induced T).filter fun a => G.src a ∈ X

def dense (T : Finset V) : Prop := 3 * T.card < (G.induced T).card

variable {G} {T X : Finset V} {x : V} {a : E}

lemma mem_induced : a ∈ G.induced T ↔ a ∈ G.darts ∧ G.src a ∈ T ∧ G.dst a ∈ T :=
  mem_filter

lemma mem_star : a ∈ G.star T x ↔ a ∈ G.induced T ∧ G.src a = x := mem_filter

lemma mem_hits : a ∈ G.hits T X ↔ a ∈ G.induced T ∧ G.src a ∈ X := mem_filter

lemma rev_ne (ha : a ∈ G.darts) : G.rev a ≠ a := by
  intro he
  exact G.label_distinct (G.tag a) ((G.opposite a ha).symm.trans (congrArg G.tag he))

lemma dst_rev (G : Graph V E S) (a : E) : G.dst (G.rev a) = G.src a := by
  rw [dst, G.reverse a]

lemma rev_mem (ha : a ∈ G.induced T) : G.rev a ∈ G.induced T := by
  obtain ⟨ha, hx, hy⟩ := mem_induced.mp ha
  exact mem_induced.mpr ⟨G.paired _ ha, hy, (G.dst_rev a).symm ▸ hx⟩

lemma induced_univ [Fintype V] (G : Graph V E S) : G.induced univ = G.darts := by
  ext a
  simp [mem_induced]

lemma dense.nonempty (hd : G.dense T) : T.Nonempty := by
  by_contra! h
  subst T
  simp [dense, induced] at hd

lemma minimal [Fintype V] (hd : 3 * Fintype.card V < G.darts.card) :
    ∃ T, G.dense T ∧ ∀ U, G.dense U → T.card ≤ U.card := by
  let good := (univ : Finset V).powerset.filter G.dense
  have h : (univ : Finset V) ∈ good := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (Subset.refl _), by simpa [dense, induced_univ] using hd⟩
  obtain ⟨T, hT, hmin⟩ := good.exists_min_image Finset.card ⟨_, h⟩
  exact ⟨T, (mem_filter.mp hT).2, fun U hU =>
    hmin U (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hU⟩)⟩

end Graph
end DistinctPressure.Nonbacktracking
