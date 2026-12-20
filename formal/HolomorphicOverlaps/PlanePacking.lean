import HolomorphicOverlaps.PlaneImage

/-!
# The simultaneous forward and reverse testing set

An arbitrary finite packing is allowed on each side. When the image
of the reverse testing set avoids the forward testing set, their union
has connected complement, regardless of its number of components.
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric

structure Packing {κ : Type*} (E : κ → Set ℂ) : Prop where
  disk : ∀ i, Round (E i)
  separate : ∀ i j, i ≠ j → Disjoint (E i) (E j)

variable {κ ν : Type*} {E : κ → Set ℂ} {F : ν → Set ℂ}
  {q b : ℂ} {τ : ℝ}

lemma Packing.image (h : Packing E) (ht : 0 < τ) (hq : q ∉ ⋃ i, E i) (b : ℂ) :
    Packing (fun i => poleMap b q τ '' E i) := by
  have hu : InjOn (poleMap b q τ) (⋃ i, E i) := by
    have hl : LeftInvOn (poleMap q b τ) (poleMap b q τ) (⋃ i, E i) :=
      fun z hz => poleMap_inverse _ ht (sub_ne_zero.mp (pole_ne hq z hz))
    exact hl.injOn
  refine ⟨fun i => (h.disk i).pole_image ht (fun hx => hq (mem_iUnion.mpr ⟨i, hx⟩)) b, ?_⟩
  intro i j hne
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hxy := hu (mem_iUnion.mpr ⟨j, hy⟩) (mem_iUnion.mpr ⟨i, hx⟩) he
  exact disjoint_left.mp (h.separate i j hne) hx (hxy ▸ hy)

variable [Finite κ] [Finite ν]

lemma Packing.compact (h : Packing E) : IsCompact (⋃ i, E i) :=
  isCompact_iUnion (fun i => (h.disk i).compact)

lemma Packing.join (h : Packing E) (g : Packing F)
    (hd : Disjoint (⋃ i, E i) (⋃ j, F j)) :
    IsPreconnected ((⋃ i, E i) ∪ (⋃ j, F j))ᶜ := by
  have hh := complement_disks h.disk h.separate
  have hr : ∀ j, F j ⊆ (⋃ i, E i)ᶜ := by
    intro j x hx hy
    exact disjoint_left.mp hd hy (mem_iUnion.mpr ⟨j, hx⟩)
  have he : ((⋃ i, E i) ∪ (⋃ j, F j))ᶜ = (⋃ i, E i)ᶜ \ (⋃ j, F j) := by
    ext x
    simp
  rw [he]
  exact remove_family hh h.compact.isClosed.isOpen_compl g.disk g.separate hr

lemma Packing.two_tests (h : Packing E) (g : Packing F) (ht : 0 < τ)
    (hq : q ∉ ⋃ j, F j) (hd : Disjoint (⋃ i, E i) (poleMap b q τ '' ⋃ j, F j)) :
    IsPreconnected ((⋃ i, E i) ∪ (poleMap b q τ '' ⋃ j, F j))ᶜ := by
  rw [image_iUnion] at hd ⊢
  exact h.join (g.image ht hq b) hd

end HolomorphicOverlaps
