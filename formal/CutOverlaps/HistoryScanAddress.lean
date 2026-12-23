import CutOverlaps.HistoryScanResize

/-! The starting information consists of a short suffix and
the cell of the image of zero at the central resolution. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Decision

def plane (z : ℂ) (j : Fin 2) := if j.val = 0 then z.re else z.im

theorem plane_dist (x y : ℂ) (j : Fin 2) : |plane x j-plane y j| ≤ dist x y := by
  rw [dist_eq_norm]
  unfold plane
  split
  · exact Complex.abs_re_le_norm (x-y)
  · exact Complex.abs_im_le_norm (x-y)

theorem plane_close {x y : ℂ} {e : ℝ} (same : ∀ j : Fin 2, |plane x j-plane y j| ≤ e) :
    dist x y ≤ 2*e := by
  rw [dist_eq_norm,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (same 0) (same 1))

variable (q : Pack A) (φ : A → ℂ → ℂ)

def center (l : ℕ) (x : Path q.R) := composeMaps (q.map φ) l x 0

theorem record_center (l v : ℕ) : Indexing (CutOverlaps.words q.R l)
    (fun x j => digit v 0 (plane (center q φ l x) j)) := by
  intro x y h
  funext j
  simp only [center,maps_agree (q.map φ) l (x := y) (y := x) h]

def address (l v : ℕ) := Signal.recording (record_center q φ l v)

theorem address_at (l v : ℕ) (x y : Path q.R) :
    y ∈ (address q φ l v).atPoint x ↔
      ∀ j, digit v 0 (plane (center q φ l y) j) = digit v 0 (plane (center q φ l x) j) := by
  change (fun j => digit v 0 (plane (center q φ l y) j)) =
    (fun j => digit v 0 (plane (center q φ l x) j)) ↔ _
  exact funext_iff

theorem address_near {l v : ℕ} {x y : Path q.R} (same : y ∈ (address q φ l v).atPoint x) :
    dist (center q φ l x) (center q φ l y) ≤ 2*period v :=
  plane_close (fun j => Phase.close (((address_at _ _ _ _ _ _).mp same j).symm))

def start (k t v : ℕ) := (address q φ (k+t) v).pair (Grid.moved (CutOverlaps.words q.R t) k)

theorem start_known (k t v : ℕ) :
    (CutOverlaps.words q.R (k+t)).refines (start q φ k t v) := by
  refine (Signal.records (record_center q φ (k+t) v)).pair ?_
  rw [Chunk.join_words]
  exact snd _ _

theorem start_suffix (k m v : ℕ) {x y : Path q.R} (h : y ∈ (start q φ k m v).atPoint x) :
    block 0 m (shift k y) = block 0 m (shift k x) := h.2

end CutOverlaps.History.Sets.Scan
