import CutOverlaps.SplitBuild

/-! Index a finite observation by its nonempty fibers and
give each fiber an explicit enumeration. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Split

variable {n : ℕ} {D : Type*} (σ : Fin n → D)

abbrev Tags := ↥(univ.image σ)

def tag (i : Fin n) : Tags σ := ⟨σ i,mem_image_of_mem _ (mem_univ _)⟩

def group (t : Tags σ) := univ.filter (fun i => tag σ i = t)

theorem mem (t : Tags σ) (i : Fin n) : i ∈ group σ t ↔ tag σ i = t := by
  simp only [group,mem_filter,mem_univ,true_and]

theorem represented (t : Tags σ) : (group σ t).Nonempty := by
  obtain ⟨i,_,h⟩ := mem_image.mp t.property
  exact ⟨i,(mem σ t i).mpr (Subtype.ext h)⟩

def atIndex (t : Tags σ) (j : Fin (group σ t).card) :=
  ((group σ t).equivFin.symm j).val

theorem at_mem (t : Tags σ) (j : Fin (group σ t).card) :
    atIndex σ t j ∈ group σ t := ((group σ t).equivFin.symm j).property

theorem at_tag (t : Tags σ) (j : Fin (group σ t).card) :
    tag σ (atIndex σ t j) = t :=
  (mem σ t _).mp (at_mem σ t j)

theorem at_value (t : Tags σ) (j : Fin (group σ t).card) :
    σ (atIndex σ t j) = t.val := congrArg Subtype.val (at_tag σ t j)

theorem at_sum (t : Tags σ) (f : Fin n → ℝ) :
    ∑ j, f (atIndex σ t j) = ∑ i ∈ group σ t, f i := by
  refine sum_bij (fun j _ => atIndex σ t j) (fun j _ => at_mem σ t j) ?_ ?_
    (fun _ _ => rfl)
  · intro i _ j _ h
    exact (group σ t).equivFin.symm.injective (Subtype.ext h)
  intro i hi
  exact ⟨(group σ t).equivFin ⟨i,hi⟩,mem_univ _,by simp [atIndex]⟩

theorem partition (f : Fin n → ℝ) :
    ∑ t : Tags σ, ∑ i ∈ group σ t, f i = ∑ i, f i := by
  have maps (i) (_ : i ∈ univ) : tag σ i ∈ univ := mem_univ _
  exact sum_fiberwise_of_maps_to maps f

end CutOverlaps.Dictionary.Split
