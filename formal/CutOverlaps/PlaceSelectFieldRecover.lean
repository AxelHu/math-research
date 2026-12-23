import CutOverlaps.PlaceSelectFieldTransfer

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Places

variable {f : ℂ → ℂ} {S X : Set ℂ}

theorem Controlled.restrict (q : Controlled f) (h : Narrow X)
    (m : MapsTo f S X) (endgame : ∀ T ⊆ S, (f '' T).Finite → Narrow T) : Narrow S := by
  induction h generalizing S with
  | finite h => exact endgame S Subset.rfl (h.subset m.image_subset)
  | cut v kind _ ih =>
    apply q v kind S
    intro R
    exact ih R (fun _ x => ⟨m x.1,x.2⟩)
      (fun T sub => endgame T (sub.trans inter_subset_left))

variable {ι : Type*} {k : ι → ℂ → ℂ}

theorem restrict_many (I : Finset ι) (q : ∀ i, Controlled (k i))
    (h : ∀ i, Narrow (k i '' S))
    (endgame : ∀ T ⊆ S, (∀ i ∈ I, (k i '' T).Finite) → Narrow T) : Narrow S := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact endgame S Subset.rfl (by simp)
  | @insert i I n ih =>
    apply (q i).restrict (h i) (mapsTo_image _ _)
    intro U sub hi
    apply ih (fun j => below (h j) (image_mono sub))
    intro V small rest
    exact endgame V (small.trans sub) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact hi.subset (image_mono small)
      exact rest _ e)

/-- A finite list of controlled coordinates separating points
allows the finiteness test to be proved one coordinate at a time. -/
theorem recover [Fintype ι] (q : ∀ i, Controlled (k i))
    (h : ∀ i, Narrow (k i '' S))
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i, k i x = k i y) → x = y) : Narrow S := by
  apply restrict_many Finset.univ q h
  intro T sub fin
  refine .finite (Set.Finite.of_injOn (f:=fun x i => k i x) ?_ ?_
    (Set.Finite.pi' (t:=fun i => k i '' T) (fun i => fin i (Finset.mem_univ _))))
  · exact fun x hx i => mem_image_of_mem _ hx
  exact fun x hx y hy e => inj x (sub hx) y (sub hy) (congrFun e)

end CutOverlaps.PlaceSelect.FieldTools
