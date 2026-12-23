import CutOverlaps.PlaceSelectPulseProduct

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

variable {F : RealMultipliers.OpenFamily Ω q.map}
    {W : B → Word A n} {u v : Path B} {x y : ℂ}
    (c : Core F K) (real : q.real) (d : Separated W q K l)

include c real d in
theorem gap (hx : x ∈ K) (hy : y ∈ K) (ne : block 0 m u ≠ block 0 m v) :
    period (l*m) ≤ dist
      (multiply (affine q.factor q.b) (n*m) (spell W u) x)
      (multiply (affine q.factor q.b) (n*m) (spell W v) y) := by
  induction m generalizing u v with
  | zero => exact False.elim (ne (funext fun i => Fin.elim0 i))
  | succ m ih =>
    rw [full W real,full W real]
    by_cases eq : u 0 = v 0
    · have nv : block 0 m (shift 1 u) ≠ block 0 m (shift 1 v) :=
        fun h => ne (block_ext eq h)
      rw [eq,apply_dist,Nat.mul_succ,add_comm,Angles.period_add]
      exact mul_le_mul (d.low _) (ih nv) (period_pos _).le (norm_nonneg _)
    have lt : period (l*(m+1)) ≤ period l :=
      tolerance_anti (Nat.cast_le.mpr (by rw [Nat.mul_succ]; omega))
    exact lt.trans (d.apart _ _ eq _ (maps c real _ hx _) _ (maps c real _ hy _))

include c real d in
theorem partial_gap (hx : x ∈ K) (hy : y ∈ K) (i : Fin n) (eq : u 0 = v 0)
    (ne : block 1 m u ≠ block 1 m v) :
    period (l*(m+1)) ≤ dist
      (multiply (affine q.factor q.b) (n*(m+1)) (atTime W i u) x)
      (multiply (affine q.factor q.b) (n*(m+1)) (atTime W i v) y) := by
  let f := affine q.factor q.b
  let N := n*(m+1)
  have fullNe : block 0 (m+1) u ≠ block 0 (m+1) v := by
    intro ee
    apply ne
    funext j
    simpa [block,add_comm] using congrFun ee j.succ
  have h := gap c real d
    (maps c real (shift N (spell W u)) hx i)
    (maps c real (shift N (spell W v)) hy i) fullNe
  have align (w : Path B) (z : ℂ) :
      multiply f N (spell W w) (multiply f i (shift N (spell W w)) z) =
      RealMultipliers.word q.map (List.ofFn (block 0 i (spell W w)))
        (multiply f N (atTime W i w) z) := by
    change (multiply f N (spell W w)*multiply f i (shift N (spell W w))) z = _
    rw [←multiply_add,add_comm,multiply_add]
    exact action real _ _
  rw [align u,align v,shorter_prefix i.isLt.le (show block 0 n (spell W u) =
    block 0 n (spell W v) by rw [first,first,eq]),apply_dist] at h
  exact h.trans (mul_le_of_le_one_left dist_nonneg (Guard.norm_le _ _))

end Pulse
end Variation

end CutOverlaps.History.Sets
