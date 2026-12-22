import CutOverlaps.PairNormalPlanes

/-! Projection with a larger restricted kernel factors linearly through
the other projection on the span. No uniform lower bound is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


theorem factor_on (le : V ⊓ L ≤ T) :
    ∃ B : Endo K, ∀ x ∈ L, B (perpendicular V x) = perpendicular T x := by
  let f := (perpendicular V).toLinearMap.comp L.subtype
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨e,he⟩ := (L.subtype.comp g).exists_extend
  refine ⟨(perpendicular T).comp e.toContinuousLinearMap,?_⟩
  intro x hx
  let y : L := ⟨x,hx⟩
  let u := f.rangeRestrict y
  have e1 : e (perpendicular V x) = (g u).val := LinearMap.congr_fun he u
  have e2 : perpendicular V (g u).val = perpendicular V x :=
    congrArg (fun a : LinearMap.range f => a.val) (LinearMap.congr_fun hg u)
  change perpendicular T (e (perpendicular V x)) = perpendicular T x
  rw [e1,←sub_eq_zero,←map_sub,kernel]
  refine le ⟨?_,L.sub_mem (g u).property hx⟩
  apply (kernel V _).mp
  rwa [map_sub,sub_eq_zero]


end CutOverlaps.Dictionary.MetricCode
