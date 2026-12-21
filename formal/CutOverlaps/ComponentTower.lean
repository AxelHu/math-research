import CutOverlaps.ClusterGap
import CutOverlaps.Schedule
import CutOverlaps.Histories

/-! The two reports Qᵢ and Zᵢ for the dyadic target schedule.
All distances refer to actual products, even for nongeneric
spellings and arbitrary overlaps. -/

noncomputable section
open MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A M : Type*} [Monoid M] [MetricSpace M] [Fintype A] [Nonempty A]

def Q (f : A → M) (c n : ℕ) : Tower A n (fun _ => Set (Word A n)) where
  label i := label f n (tolerance (scale c n i))
  refines i _ _ := refine_label (tolerance_anti (scale_mono c n (Nat.le_succ i)))

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def Z (f : A → M) (c n s i : ℕ) : Cells (Path A) :=
  report f (spanLength n s (2^i)) (tolerance (scale c n i ^ (7/2:ℝ)))

theorem reading (f : A → M) (c n i : ℕ) :
    (Q f c n).reading i = report f n (tolerance (scale c n i)) := rfl

theorem finer (f : A → M) (c n i : ℕ) :
    (Q f c n).reading (i+1) = report f n (tolerance (scale c n i ^ 2)) := by
  rw [reading,scale_step]

theorem resolves_Q (f : A → M) (c n i : ℕ) :
    (productLabel f n).refines ((Q f c n).reading i) :=
  resolves f n (tolerance_pos _).le

variable {c n s i : ℕ} {f : A → M} {x y : Path A}

theorem terminal_Q (f : A → M) (hc : 0 < c) (hn : 0 < n) :
    ∀ᶠ i in atTop, (Q f c n).reading i = productLabel f n :=
  terminal f n (fun _ => (tolerance_pos _).le) (scale_limit hc hn)

theorem close_Q (h : x ∈ ((Q f c n).reading i).atPoint y) :
    dist (multiply f n x) (multiply f n y) ≤ tolerance (scale c n i) :=
  report_close (tolerance_pos _).le h

theorem close_Z (h : x ∈ (Z f c n s i).atPoint y) :
    dist (multiply f (spanLength n s (2^i)) x) (multiply f (spanLength n s (2^i)) y) ≤
      tolerance (scale c n i ^ (7/2:ℝ)) :=
  report_close (tolerance_pos _).le h

theorem width_long (hc : 0 < c) (n i : ℕ) : n ≤ width c n i :=
  (Nat.le_mul_of_pos_left n hc).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem apart_finer (hc : 0 < c) (hm : Fintype.card A ≤ n)
    (h : x ∉ ((Q f c n).reading (i+1)).atPoint y) :
    tolerance (2 * scale c n i ^ 2) < dist (multiply f n x) (multiply f n y) := by
  rw [finer] at h
  have lo := width_long hc n i
  exact lt_of_le_of_lt (refined_gap (hm.trans lo) lo) (report_apart h)

theorem apart_Z (hc : 0 < c) (hm : Fintype.card A ≤ n) (big : 2 ≤ n)
    (hs : n ≤ s) (hs' : s ≤ c*n) (h : x ∉ (Z f c n s i).atPoint y) :
    tolerance (scale c n i ^ 4) <
      dist (multiply f (spanLength n s (2^i)) x) (multiply f (spanLength n s (2^i)) y) := by
  have lo := width_long hc n i
  exact lt_of_le_of_lt
    (tree_gap (hm.trans lo) (schedule_length hs hs' i) (big.trans lo)) (report_apart h)

end CutOverlaps.Components
