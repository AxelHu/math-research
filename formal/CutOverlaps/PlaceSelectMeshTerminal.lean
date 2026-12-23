import CutOverlaps.PlaceSelectMeshGeometry

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open Cells DistinctPressure.PacketGain TestGeometry
variable {P : Cells (Path q.R)} {ρ : ℝ}
include p

theorem with_extra (uniform : q.Uniform φ I P k ρ) :
    q.Uniform φ I (P.pair (q.later k l)) (k+l) ρ := by
  intro x y h z hz
  have ext : block 0 l (shift k y) = block 0 l (shift k x) := h.2
  rw [compose_add,compose_add,maps_agree (q.map φ) l ext,Function.comp_apply,Function.comp_apply]
  exact uniform _ _ h.1 _ (compose_invariant (fun j _ hv => (q.system p).forward j
    ((q.system p).sub hv)) _ _ hz)

theorem terminal (uniform : q.Uniform φ I P k ρ) (l : ℕ) (w : ℕ)
    (small : ρ ≤ period (w+1)) :
    entropy q.paths univ (q.location p w) ((P.pair (q.later k l)).pair
      (Grid.moved (q.location p (w+2)) (k+l))) ≤ nine := by
  refine q.fixed_bill p _ ?_
  intro x y h
  have last : shift (k+l:ℕ) y ∈ (q.location p (w+2)).atPoint (shift (k+l:ℕ) x) := h.2
  have near := q.size p last
  rw [← Phase.finer (w+1)] at near
  have left := q.weak p (k+l) x (q.point_mem p (shift (k+l:ℕ) x))
    (q.point_mem p (shift (k+l:ℕ) y))
  have right := q.with_extra p (l := l) uniform x y h.1 _ (q.point_mem p (shift (k+l:ℕ) y))
  rw [q.unroll p (k+l) x,q.unroll p (k+l) y,Phase.finer w,two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (left.trans near) (right.trans small))

end Pack

end CutOverlaps.History.Sets
