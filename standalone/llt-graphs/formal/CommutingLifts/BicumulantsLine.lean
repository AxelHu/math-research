module
public import CommutingLifts.BicumulantsBoard

/-!
# Closing gaps on one axis and recovering every earlier coordinate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Line
variable {C G : Type*} [LinearOrder C] [Fintype C] (c : C → G)

def earlier (i : C) := univ.filter (fun j => c j = c i ∧ j < i)

def height (i : C) := (earlier c i).card

theorem earlier_iff (i j : C) :
    j ∈ earlier c i ↔ c j = c i ∧ j < i := by simp [earlier]

theorem strict {i j : C} (he : c i = c j) (hl : i < j) :
    height c i < height c j := by
  apply Finset.card_lt_card
  refine ⟨fun k hk => ?_, fun hs => ?_⟩
  · obtain ⟨ha,hb⟩ := (earlier_iff c _ _).mp hk
    exact (earlier_iff c _ _).mpr ⟨ha.trans he,hb.trans hl⟩
  · exact (lt_irrefl i) ((earlier_iff c _ _).mp
      (hs ((earlier_iff c _ _).mpr ⟨he,hl⟩))).2

theorem unique {i j : C} (he : c i = c j) (h : height c i = height c j) : i = j :=
  le_antisymm (not_lt.mp fun hl => (strict c he.symm hl).ne h.symm)
    (not_lt.mp fun hl => (strict c he hl).ne h)

theorem inj (i : C) : Set.InjOn (height c) (earlier c i : Set C) := by
  intro a ha b hb h
  exact unique c (((earlier_iff c _ _).mp ha).1.trans ((earlier_iff c _ _).mp hb).1.symm) h

theorem image (i : C) : (earlier c i).image (height c) = range (height c i) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨he,hl⟩ := (earlier_iff c _ _).mp hj
    exact mem_range.mpr (strict c he hl)
  · rw [card_range,card_image_of_injOn (inj c i)]
    exact le_rfl

theorem exists_le (j : C) (k : ℕ) (hk : k ≤ height c j) :
    ∃ i, c i = c j ∧ height c i = k ∧ i ≤ j := by
  rcases hk.eq_or_lt with rfl|h
  · exact ⟨j,rfl,rfl,le_rfl⟩
  · obtain ⟨i,hi,he⟩ := mem_image.mp ((image c j).symm ▸ mem_range.mpr h :
        k ∈ (earlier c j).image (height c))
    obtain ⟨ht,hl⟩ := (earlier_iff c _ _).mp hi
    exact ⟨i,ht,he,hl.le⟩

variable {R : Type*} [CommRing R] (X : C → R)

def params (a : G) (k : ℕ) : R :=
  if h : ∃ i, c i = a ∧ height c i = k then X h.choose else 0

@[simp] theorem at_height (i : C) : params c X (c i) (height c i) = X i := by
  have h : ∃ j, c j = c i ∧ height c j = height c i := ⟨i,rfl,rfl⟩
  rw [params,dite_eq_left h,unique c h.choose_spec.1 h.choose_spec.2]

theorem at_node (i : C) :
    Newton.basis (params c X (c i)) (height c i) (height c i) =
      ∏ j ∈ earlier c i, (X i - X j) := by
  rw [Newton.basis,← image,prod_image (inj c i)]
  apply prod_congr rfl
  intro j hj
  rw [at_height,← ((earlier_iff c i j).mp hj).1,at_height]

end Line

end Bicumulants

end
end CommutingLifts
