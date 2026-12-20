import DistinctPressure.WalkCore

/-!
# Nonbacktracking states and the number of possible next labels

A state is the previously traversed dart of the induced graph. At
time zero it is just a choice of one forbidden outgoing edge.
-/

noncomputable section
namespace DistinctPressure.Nonbacktracking.Graph
open Finset
open scoped Classical

variable {V E S : Type*} {G : Graph V E S} {T : Finset V}

abbrev State (G : Graph V E S) (T : Finset V) := {a : E // a ∈ G.induced T}

def choices (G : Graph V E S) (T : Finset V) (a : E) : Finset E :=
  (G.star T (G.dst a)).erase (G.rev a)

structure Next {G : Graph V E S} {T : Finset V} (e f : G.State T) : Prop where
  joined : G.src f.val = G.dst e.val
  new : G.tag f.val ≠ G.bar (G.tag e.val)

lemma State.active (a : G.State T) : a.val ∈ G.darts := (mem_induced.mp a.property).1

lemma State.arrival (a : G.State T) : G.dst a.val ∈ T := (mem_induced.mp a.property).2.2

lemma State.count (a : G.State T) :
    (G.choices T a.val).card + 1 = G.degree T (G.dst a.val) :=
  card_erase_add_one (mem_star.mpr ⟨rev_mem a.property, rfl⟩)

lemma State.pick (a : G.State T) {e : E} (he : e ∈ G.choices T a.val) :
    ∃ b : G.State T, b.val = e ∧ Next a b := by
  obtain ⟨hn, hs⟩ := mem_erase.mp he
  obtain ⟨hm, hx⟩ := mem_star.mp hs
  refine ⟨⟨e, hm⟩, rfl, hx, ?_⟩
  intro heq
  exact hn (G.determined e (mem_induced.mp hm).1 (G.rev a.val) (G.paired _ a.active)
    hx (heq.trans (G.opposite a.val a.active).symm))

lemma Core.start (hc : G.Core T) : Nonempty (G.State T) := by
  obtain ⟨x, hx⟩ := hc.vertices
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hc.minimum x hx))
  exact ⟨a, (mem_star.mp ha).1⟩

lemma Core.next (hc : G.Core T) (a : G.State T) : ∃ b : G.State T, Next a b := by
  have hp : 0 < (G.choices T a.val).card := by
    have h := hc.minimum _ a.arrival
    have he := a.count
    omega
  obtain ⟨e, he⟩ := card_pos.mp hp
  obtain ⟨b, _, hb⟩ := a.pick he
  exact ⟨b, hb⟩

lemma State.two (a : G.State T) (hd : 3 ≤ G.degree T (G.dst a.val)) :
    ∃ b c : G.State T, Next a b ∧ Next a c ∧ G.tag b.val ≠ G.tag c.val := by
  have hp : 1 < (G.choices T a.val).card := by
    have he := a.count
    omega
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp hp
  obtain ⟨b, hb, h₁⟩ := a.pick he
  obtain ⟨c, hc, h₂⟩ := a.pick hf
  refine ⟨b, c, h₁, h₂, ?_⟩
  intro heq
  have he' := G.determined _ b.active _ c.active (h₁.joined.trans h₂.joined.symm) heq
  exact hne (hb.symm.trans (he'.trans hc))

end DistinctPressure.Nonbacktracking.Graph
