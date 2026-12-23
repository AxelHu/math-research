import CutOverlaps.PlaceSelectMeshSource
import CutOverlaps.MetricCoding
import CutOverlaps.RealPlane

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

include p

theorem keep (w : List A) : MapsTo (RealMultipliers.word φ w) V V := by
  induction w with
  | nil => exact mapsTo_id _
  | cons j w ih => exact fun _ hx => p.sys.sub (p.sys.forward j (ih hx))

theorem strict (w : List A) (pos : 0 < w.length) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V)
    (ne : x ≠ y) : dist (RealMultipliers.word φ w x) (RealMultipliers.word φ w y) < dist x y := by
  induction w with
  | nil => simp at pos
  | cons j w ih =>
    have h := p.sys.strict j _ (keep p w hx) _ (keep p w hy)
      (fun eq => ne (Sets.injective_word F w (p.inside hx) (p.inside hy) eq))
    by_cases hw : 0 < w.length
    · exact h.trans (ih hw)
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact h

theorem system : RegularSystem (q.map φ) I V := by
  apply RegularSystem.analytic p.sys.compact p.sys.inside
  · intro j
    have pos := q.positive j
    unfold map
    cases eq : q.word j with
    | nil => simp [eq] at pos
    | cons a w => exact (p.sys.forward a).comp (keep p w)
  · exact fun j _ hx _ hy ne => strict p _ (q.positive j) hx hy ne
  · exact fun j => (Sets.injective_word F _).mono p.inside
  · exact fun j => (F.hol _).mono p.inside
  · exact fun j _ hx => RealMultipliers.no_critical F.op (F.hol _) (Sets.injective_word F _) (p.inside hx)

def model : Realized (q.map φ) I Bool := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  let s := (q.system p).shrinking.plane ⟨0, interior_subset p.room⟩ isometry_subtype_coe
  exact ⟨I,V,Subset.rfl,q.system p,s,fun w => (s.point w).property,(q.system p).same⟩

end Pack

end CutOverlaps.History.Sets
