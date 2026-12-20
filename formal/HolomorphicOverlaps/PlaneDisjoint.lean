import HolomorphicOverlaps.PlanePuncture

/-!
# Complement of a finite disjoint family of round disks
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric

def Round (A : Set ℂ) : Prop := ∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧ A = closedBall c r

lemma Round.compact {A : Set ℂ} (h : Round A) : IsCompact A := by
  obtain ⟨c, r, _, rfl⟩ := h
  exact isCompact_closedBall _ _

variable {κ : Type*} {E : κ → Set ℂ} {S : Set ℂ}

lemma remove_finitely (hs : IsPreconnected S) (ho : IsOpen S)
    (he : ∀ i, Round (E i)) (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hk : ∀ i, E i ⊆ S) (t : Finset κ) :
    IsPreconnected (S \ ⋃ i ∈ t, E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hs
  | @insert i s hi ih =>
    have hu : IsOpen (S \ ⋃ j ∈ s, E j) :=
      ho.sdiff ((s.finite_toSet.isCompact_biUnion (fun j _ => (he j).compact)).isClosed)
    have hv : E i ⊆ S \ ⋃ j ∈ s, E j := by
      intro z hz
      refine ⟨hk i hz, ?_⟩
      intro h
      obtain ⟨j, hj, h'⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (hd i j (fun h => hi (h ▸ hj))) hz h'
    rw [Finset.set_biUnion_insert, union_comm, ← diff_diff]
    obtain ⟨c, r, hr, ha⟩ := he i
    rw [ha] at hv ⊢
    exact remove_closed_disk ih hu hr hv

theorem remove_family [Finite κ] (hs : IsPreconnected S) (ho : IsOpen S)
    (he : ∀ i, Round (E i)) (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hk : ∀ i, E i ⊆ S) : IsPreconnected (S \ ⋃ i, E i) := by
  letI := Fintype.ofFinite κ
  simpa using remove_finitely hs ho he hd hk Finset.univ

theorem complement_disks [Finite κ] (he : ∀ i, Round (E i))
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) : IsPreconnected (⋃ i, E i)ᶜ := by
  have heq : (⋃ i, E i)ᶜ = univ \ ⋃ i, E i := by ext z; simp
  rw [heq]
  exact remove_family isPreconnected_univ isOpen_univ he hd (fun _ => subset_univ _)

end HolomorphicOverlaps
