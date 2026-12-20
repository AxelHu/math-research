import HolomorphicOverlaps.PlaneHistory
import DistinctPressure.WalkChoice

/-!
# Turning the two witnessed partial permutations into a graph of darts

The positive labels are not necessarily all labels. The only additional
condition is that the two positive labels and their inverses are distinct.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.Nonbacktracking Finset
open scoped Classical

variable {I κ : Type*} {b : κ → κ} {u : Bool → κ}

def side (b : κ → κ) (u : Bool → κ) (p : Bool × Bool) :=
  if p.1 then b (u p.2) else u p.2

structure Ports (b : κ → κ) (u : Bool → κ) : Prop where
  inverse : Function.Involutive b
  distinct : ∀ s, b s ≠ s
  four : Function.Injective (side b u)

namespace Ports

abbrev Dart (I : Type*) := Bool × Bool × I

def reverse (p : Dart I) : Dart I := (!p.1, p.2)

def origin (F : κ → PartialEquiv I I) (u : Bool → κ) (p : Dart I) : I :=
  if p.1 then F (u p.2.1) p.2.2 else p.2.2

variable [Fintype I] (h : Ports b u) (F : κ → PartialEquiv I I)

def oriented (h : Ports b u) (F : κ → PartialEquiv I I) : Graph I (Dart I) κ where
  darts := univ ×ˢ arrows (F ∘ u)
  src := origin F u
  rev := reverse
  tag p := side b u (p.1, p.2.1)
  bar := b
  label_inverse := h.inverse
  label_distinct := h.distinct
  reverse := by rintro ⟨j, x⟩; simp [reverse]
  paired := by
    intro p hp
    exact mem_product.mpr ⟨mem_univ _, (mem_product.mp hp).2⟩
  opposite := by
    rintro ⟨j, i, x⟩ _
    cases j <;> simp [side, reverse, h.inverse (u i)]
  determined := by
    rintro ⟨j, i, x⟩ hx ⟨k, l, y⟩ hy ho he
    have hh : (j, i) = (k, l) := h.four he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    have hxy : x = y := by
      cases j
      · exact ho
      · have hx' : x ∈ (F (u i)).source := (mem_filter.mp (mem_product.mp hx).2).2
        have hy' : y ∈ (F (u i)).source := (mem_filter.mp (mem_product.mp hy).2).2
        exact (F (u i)).injOn hx' hy' ho
    rw [hxy]

lemma edge (hi : ∀ s, F (b s) = (F s).symm) (p : Dart I)
    (hp : p ∈ (h.oriented F).darts) :
    (h.oriented F).src p ∈ (F ((h.oriented F).tag p)).source ∧
      F ((h.oriented F).tag p) ((h.oriented F).src p) = (h.oriented F).dst p := by
  rcases p with ⟨j, i, x⟩
  have hx : x ∈ (F (u i)).source := (mem_filter.mp (mem_product.mp hp).2).2
  cases j
  · exact ⟨hx, rfl⟩
  · change F (u i) x ∈ (F (b (u i))).source ∧ F (b (u i)) (F (u i) x) = x
    rw [hi]
    exact ⟨(F (u i)).map_source hx, (F (u i)).left_inv hx⟩

end Ports
end HolomorphicOverlaps
