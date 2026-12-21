import CutOverlaps.SegmentReports

/-! Retain a real interval strictly containing the original
one. The return-count estimate will be needed only for this
real realization, without complex inverse branches as input. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift
open Components Phase

variable {A : Type*} [MeasurableSpace A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}

structure Comparison (r : Realized f I Unit) (q : Realized g J Unit) : Prop extends Aligned r q where
  whole : Trace f g r.core
  contains : line r.core ⊆ q.core

namespace Comparison

variable (h : Comparison r q)
include h

theorem gap (n : ℕ) (x y : Path A) :
    dist (multiply r.system.inner n x) (multiply r.system.inner n y) ≤
      dist (multiply q.system.inner n x) (multiply q.system.inner n y) := by
  rw [r.system.close _ _ _ dist_nonneg]
  intro z hz
  have inv (a : A) : MapsTo (f a) r.core r.core :=
    fun _ hit => r.system.forward a (r.system.sub hit)
  have mem : (z:ℂ) ∈ q.core := h.contains ⟨z,hz,rfl⟩
  have up := (q.system.close n x y dist_nonneg).mp le_rfl _ mem
  rwa [h.whole.words inv _ _ hz,h.whole.words inv _ _ hz,
    Complex.isometry_ofReal.dist_eq] at up

theorem restrict {n : ℕ} {P : Cells (Path A)} {δ : ℝ} (acc : Accurate q.system.inner n P δ) :
    Accurate r.system.inner n P δ :=
  fun x y eq => (h.gap n x y).trans (acc x y eq)

theorem apart {n : ℕ} {P : Cells (Path A)} {δ : ℝ} (far : Apart r.system.inner n P δ) :
    Apart q.system.inner n P δ :=
  fun x y ne => (far x y ne).trans (h.gap n x y)

theorem exponential {p : Process A} {S : ℝ} (reports : ExpReports q.system.inner p S) :
    ExpReports r.system.inner p S := by
  intro c pos
  obtain ⟨err,limit,all⟩ := reports c pos
  refine ⟨err,limit,?_⟩
  filter_upwards [all] with n ready
  obtain ⟨P,acc,cost⟩ := ready
  exact ⟨P,h.restrict acc,cost⟩

variable [Fintype A] [Nonempty A]

theorem distance (x y : Path A) :
    dist (q.observation.point x) (q.observation.point y) =
      dist (r.observation.point x) (r.observation.point y) := by
  rw [Subtype.dist_eq,Subtype.dist_eq,h.toAligned.point,h.toAligned.point,
    Complex.isometry_ofReal.dist_eq]

def view (h : Comparison r q) : Presentation r.system.inner Unit where
  coding := q.observation.coding
  point := r.observation.point
  step := r.observation.step
  upper x y i := (q.observation.upper x y i).trans_eq (h.distance x y)
  lower x y t nn e := (h.distance x y).symm.trans_le (q.observation.lower x y t nn e)

end Comparison
end CutOverlaps.Lift
