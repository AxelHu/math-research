import CutOverlaps.PlaceSelectWatchRows

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure DistinctPressure.PacketGain TestGeometry
variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "run" => RealMultipliers.word φ

variable {j v : ℕ}

def after (k l : ℕ) (w : Path q.R) := q.row (block 0 l (shift k w))

omit [Fintype A] in
theorem watch (k l : ℕ) :
    (CutOverlaps.words q.R (k+l)).refines ((CutOverlaps.words q.R k).pair (q.later k l)) :=
  Chunk.split k l

omit [Fintype A] in
theorem later_read (k l j : ℕ) : (q.later k (l+j)).refines (q.later k l) :=
  fun w _ same => ((Chunk.split (A := q.R) l j) (shift k w) same).1

omit [Fintype A] in
theorem shift_later (k l : ℕ) (w : Path q.R) :
    shift l (shift k w) = shift (k+l:ℕ) w := by
  funext i
  simp only [shift,Nat.cast_add]
  congr 1
  omega

theorem visible {w y : Path q.R} (same : y ∈ (q.later k (l+j)).atPoint w) :
    (q.nextDraw p (k+l) j y).1 = (q.nextDraw p (k+l) j w).1 := by
  have h : block 0 j (shift l (shift k y)) = block 0 j (shift l (shift k w)) :=
    ((Chunk.split (A := q.R) l j) (shift k w) same).2
  rw [q.shift_later,q.shift_later] at h
  exact h

theorem forecast (k l j : ℕ) (w : Path q.R) :
    run (q.row (block 0 k w) ++ q.after k l w)
      (run (q.row (q.nextDraw p (k+l) j w).1) (q.nextDraw p (k+l) j w).2) =
      q.point φ w := by
  change run _ (run (q.row (block 0 j (shift (k+l:ℕ) w)))
    (q.point φ (shift j (shift (k+l:ℕ) w)))) = _
  rw [q.split p,RealMultipliers.word_append,Function.comp_apply,after,
    ← q.shift_later k l w,q.split p,q.split p]

theorem location_dist {w y : Path q.R} (same : y ∈ (q.location p v).atPoint w) :
    dist (q.point φ w) (q.point φ y) ≤ 2*period v := by
  obtain ⟨one,two⟩ := (q.grid p).mp same
  rw [dist_eq_norm,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (Phase.close one.symm) (Phase.close two.symm))

end Pack

end CutOverlaps.History.Sets
