module
public import CommutingLifts.JetNextSeparate
public import CommutingLifts.JetTopAdjacent

/-!
# Projecting polarized transfer equations onto prescribed prefix counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Tags
open JetTop.Tensor
variable {A S I K : Type*} [Fintype S] [Fintype I] [CommRing K]

def cut (x y : Edge A) : ℕ :=
  if x.1 = y.1 ∧ y.2 ≤ x.2 then 1 else 0

lemma crosses (x a : Edge A) :
    cut x a = cut x (after a) + if x = a then 1 else 0 := by
  by_cases h : x.1 = a.1
  · simp only [cut, after, h, true_and, Prod.ext_iff]
    split_ifs <;> omega
  · have he : x ≠ a := fun hx => h (congrArg Prod.fst hx)
    simp [cut, after, h, he]

variable (π : S → Edge A) (μ : Edge A → ℕ)

/-- A single positive simple root added to the base weight. -/
def Raised (G : Edge A → (I → S) → K) : Prop :=
  ∀ a v, G a v ≠ 0 → ∀ x,
    total (cut x ∘ π) v = μ x + if x = a then 1 else 0

variable {π μ} {G : Edge A → (I → S) → K} {a b : S} {q : Edge A} {v : I → S}

lemma transfer_counts (h : Raised π μ G)
    (ne : step a b (G q) v ≠ 0) (x : Edge A) :
    total (cut x ∘ π) v + cut x (π a) =
      μ x + (if x = q then 1 else 0) + cut x (π b) := by
  obtain ⟨w,hw,nz⟩ : ∃ w, Single w v a b ∧ G q w ≠ 0 := by
    by_contra! hn
    apply ne
    unfold step
    apply sum_eq_zero
    intro w _
    split
    · exact hn _ ‹_›
    · rfl
  have e := hw.totals (cut x ∘ π)
  rw [h q w nz] at e
  exact e.symm

lemma weights_first (h : Raised π μ G) (ne : step a b (G q) v ≠ 0)
    (adj : π a = after (π b)) (x : Edge A) :
    total (cut x ∘ π) v = μ x + (pair (π b) q).count x := by
  have e := transfer_counts h ne x
  rw [adj, crosses x (π b)] at e
  simp only [pair, Multiset.insert_eq_cons, Multiset.count_cons,
    show ({q} : Multiset (Edge A)) = q ::ₘ 0 from rfl, Multiset.count_zero, Nat.zero_add]
  omega

lemma weights_second (h : Raised π μ G) (ne : step a b (G q) v ≠ 0)
    (adj : π a = after (after (π b))) (x : Edge A) :
    total (cut x ∘ π) v = μ x + (long (π b) q).count x := by
  have e := transfer_counts h ne x
  rw [adj, crosses x (π b), crosses x (after (π b))] at e
  simp only [long, Multiset.insert_eq_cons, Multiset.count_cons,
    show ({q} : Multiset (Edge A)) = q ::ₘ 0 from rfl, Multiset.count_zero, Nat.zero_add]
  omega

variable {s : Finset (Index A)} {source sink : Edge A → S}

def action (G : Edge A → (I → S) → K) (source sink : Edge A → S)
    (x : Index A) := step (source x.1) (sink x.1) (G x.2)

theorem sep_first (h : Raised π μ G)
    (hs : ∀ x ∈ s, π (source x.1) = after x.1)
    (ht : ∀ x ∈ s, π (sink x.1) = x.1) :
    Separated pair s (action G source sink) := by
  intro p hp q hq v np nq
  apply Multiset.ext'
  intro x
  have left := weights_first h (a := source p.1) (b := sink p.1) (q := p.2) (v := v)
    np (by rw [hs p hp, ht p hp]) x
  have right := weights_first h (a := source q.1) (b := sink q.1) (q := q.2) (v := v)
    nq (by rw [hs q hq, ht q hq]) x
  rw [ht p hp] at left
  rw [ht q hq] at right
  exact Nat.add_left_cancel (left.symm.trans right)

theorem sep_second (h : Raised π μ G)
    (hs : ∀ x ∈ s, π (source x.1) = after (after x.1))
    (ht : ∀ x ∈ s, π (sink x.1) = x.1) :
    Separated long s (action G source sink) := by
  intro p hp q hq v np nq
  apply Multiset.ext'
  intro x
  have left := weights_second h (a := source p.1) (b := sink p.1) (q := p.2) (v := v)
    np (by rw [hs p hp, ht p hp]) x
  have right := weights_second h (a := source q.1) (b := sink q.1) (q := q.2) (v := v)
    nq (by rw [hs q hq, ht q hq]) x
  rw [ht p hp] at left
  rw [ht q hq] at right
  exact Nat.add_left_cancel (left.symm.trans right)
end Tags

end JetNext

end
end CommutingLifts
