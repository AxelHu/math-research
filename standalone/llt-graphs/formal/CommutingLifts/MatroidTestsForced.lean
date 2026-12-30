module
public import CommutingLifts.MatroidTestsToggles
public import CommutingLifts.MatroidTestsCompletion

/-!
# The surviving term for a completed transversal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Cube Cube.Vertex
namespace Groups.Completion

variable {s d n : ℕ} {A : Graphic s d} {x : Fin n → Edge s} (Z : Completion A x)

abbrev Slot := ↥Z.carrier

def toggle (i : Fin n) : Z.Slot := ⟨x i,Z.contains ⟨i,rfl⟩⟩

theorem count : Fintype.card Z.Slot + height A x = d + n := by
  rw [Set.fintypeCard_eq_ncard]
  exact Z.size

theorem good_all : A.good (Subtype.val : Z.Slot → _) univ := by
  rw [OnPairs.good,coe_univ,Set.image_univ,Subtype.range_coe]
  exact Z.full

theorem only_all {J : Finset Z.Slot} (hg : A.good Subtype.val J)
    (he : ∀ i, Z.toggle i ∈ J) : J = univ := by
  have hc := Z.minimal (Subtype.val '' (J : Set Z.Slot))
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,he i,rfl⟩)
    (by rintro _ ⟨i,_,rfl⟩; exact i.prop) hg
  apply eq_univ_of_forall
  intro i
  obtain ⟨j,hj,e⟩ := hc i.prop
  exact Subtype.ext e ▸ hj

/-- For a fixed filling, unless every pair occurs in the inversion list
the full mixed difference is zero. -/
theorem select (m : Finset Z.Slot) :
    difference (fun u => A.masked Subtype.val (Toggles.remaining Z.toggle m u)) =
      if m = univ then (X-1)^(n-height A x) else 0 := by
  rw [Toggles.selection, sum_eq_single_of_mem univ (mem_univ _)]
  · have hn : Fintype.card Z.Slot - d = n-height A x := by
      have := Z.count
      omega
    rw [card_univ, hn]
    simp [Z.good_all, univ_subset_iff]
  intro J _ hJ
  exact ite_eq_right (fun h => hJ (Z.only_all h.2.1 h.2.2))

end Groups.Completion

end MatroidTests

end
end CommutingLifts
