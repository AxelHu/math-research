import HolomorphicOverlaps.PlaneDense

/-!
# Backward choices with a uniform branching interval

A state records the edge just traversed. Every state has a predecessor
and a successor. In the backward direction either the current state
or an immediate predecessor has two predecessors in distinct disks.
-/

noncomputable section
namespace HolomorphicOverlaps
open DistinctPressure.Nonbacktracking Finset

structure Arena (S I κ : Type*) (b : κ → κ) (F : κ → PartialEquiv I I) where
  label : S → κ
  base : S → I
  join : S → S → Prop
  wide : S → Prop
  active : ∀ i, base i ∈ (F (label i)).target
  step : ∀ {i j}, join i j → label i ≠ b (label j) ∧
    base i ∈ (F (label j)).source ∧ F (label j) (base i) = base j
  forward : ∀ i, ∃ j, join i j
  backward : ∀ j, ∃ i, join i j
  two : ∀ j, wide j → ∃ i k, join i j ∧ join k j ∧ label i ≠ label k
  early : ∀ j, wide j ∨ ∃ i, join i j ∧ wide i

namespace Darts
open Graph

variable {V E κ : Type*} {G : Graph V E κ} {T : Finset V}

def turn (a : G.State T) : G.State T := ⟨G.rev a.val, rev_mem a.property⟩

lemma undo (a : G.State T) : turn (turn a) = a :=
  Subtype.ext (G.reverse _)

lemma label (a : G.State T) : G.tag (turn a).val = G.bar (G.tag a.val) :=
  G.opposite _ a.active

lemma back {a c : G.State T} (h : Next a c) : Next (turn c) (turn a) := by
  refine ⟨h.joined.symm.trans (G.dst_rev c.val).symm, ?_⟩
  rw [label, label, G.label_inverse _]
  exact h.new.symm

lemma prev (hc : G.Core T) (a : G.State T) : ∃ i, Next i a := by
  obtain ⟨j, hj⟩ := hc.next (turn a)
  exact ⟨turn j, by simpa only [undo] using back hj⟩

lemma two (a : G.State T) (h : 3 ≤ G.degree T (G.src a.val)) :
    ∃ i k : G.State T, Next i a ∧ Next k a ∧ G.tag i.val ≠ G.tag k.val := by
  have ht : 3 ≤ G.degree T (G.dst (turn a).val) := by
    rw [show G.dst (turn a).val = G.src a.val from G.dst_rev a.val]
    exact h
  obtain ⟨i, k, hi, hk, hn⟩ := (turn a).two ht
  refine ⟨turn i, turn k, by simpa only [undo] using back hi,
    by simpa only [undo] using back hk, ?_⟩
  rw [label, label]
  exact G.label_inverse.injective.ne hn

lemma early (hc : G.Core T) (a : G.State T) :
    3 ≤ G.degree T (G.src a.val) ∨
      ∃ i : G.State T, Next i a ∧ 3 ≤ G.degree T (G.src i.val) := by
  obtain ⟨i, hi⟩ := prev hc a
  rcases hc.branching _ i.property with hl | hr
  · exact .inr ⟨i, hi, hl⟩
  · exact .inl (by rw [hi.joined]; exact hr)

end Darts
end HolomorphicOverlaps
