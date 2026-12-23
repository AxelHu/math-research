import CutOverlaps.PlaceSelectMeshSpan
import CutOverlaps.GridNeighbors
import CutOverlaps.PacketGainRowScales

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

open Cells DistinctPressure.PacketGain

def nine := bits (1/(Phase.count Bool:ℝ))

theorem nine_nonneg : 0 ≤ nine := by
  unfold nine Phase.count
  apply bits_nonneg <;> norm_num

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

theorem size {w u : Path q.R} {v : ℕ} (h : u ∈ (q.location p v).atPoint w) :
    dist (q.point φ w) (q.point φ u) ≤ 2 * period v := by
  rw [q.value p, q.value p]
  exact (q.model p).observation.lower w u _ (period_pos v).le
    (fun j => Phase.close (((q.code p).cell_iff.mp h j).symm))

theorem precision {R : Cells (Path q.R)} {j : ℕ} {s : ℝ}
    (close : ∀ x y, y ∈ R.atPoint x →
      dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤ s) :
    (q.code p).precision R j s := by
  intro x y h t
  have e := close x y h
  rw [q.value p,q.value p] at e
  exact ((q.model p).observation.upper _ _ t).trans e

theorem moved_bill (R : Cells (Path q.R)) (j : ℕ) {t : ℝ} (large : 2 ≤ t)
    (close : ∀ x y, y ∈ R.atPoint x →
      dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤ radius (depth t)) :
    entropy q.paths univ (Grid.moved (q.location p (depth t)) j) R ≤
      2 / (depth t:ℝ) * nine := by
  have small := q.precision p close
  have h := ((q.code p).safe_lists (q.offset p) small).rare q.paths (count_pos Bool)
    ((q.code p).safe_read (q.offset p) small)
  have exactLaw := (shift_preserving (Line.bernoulli q.ν) j).measureReal_preimage
    ((q.code p).edge_measurable (depth t) (q.offset p) (radius (depth t))).nullMeasurableSet
  exact h.trans (mul_le_mul_of_nonneg_right (exactLaw.trans_le (q.rare p large)) nine_nonneg)

theorem bill (R : Cells (Path q.R)) {t : ℝ} (large : 2 ≤ t)
    (close : ∀ x y, y ∈ R.atPoint x →
      dist (q.point φ x) (q.point φ y) ≤ radius (depth t)) :
    entropy q.paths univ (q.location p (depth t)) R ≤ 2 / (depth t:ℝ) * nine := by
  rw [← Coding.moved_zero (q.location p (depth t))]
  exact q.moved_bill p _ 0 large (by simpa [shift] using close)

theorem fixed_bill (R : Cells (Path q.R)) {v : ℕ}
    (close : ∀ x y, y ∈ R.atPoint x → dist (q.point φ x) (q.point φ y) ≤ period v) :
    entropy q.paths univ (q.location p v) R ≤ nine := by
  have small : (q.code p).precision R 0 (period v) :=
    q.precision p (by simpa [shift] using close)
  have h := ((q.code p).lists (q.offset p) small).price q.paths (count_pos Bool) MeasurableSet.univ
  rw [Coding.moved_zero,probReal_univ,one_mul] at h
  exact h

end Pack

end CutOverlaps.History.Sets
