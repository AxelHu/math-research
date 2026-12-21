import CutOverlaps.MergedPair

/-! In a merged pair the tail point distinguishes the two
spellings by membership in a single Borel set. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.PairReader
open Cells Components Phase

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    {a b : ℕ} {u v : Word A a} [Nonempty A] [CompactSpace X]

omit [CompactSpace X] [MeasurableSpace X] in
theorem tail_range {w : Word A a} {x : Path A} (spelling : block b a x = w) :
    s.point (shift b x) ∈ range (point f a w).map := by
  have h : block 0 a (shift b x) = w := (TestGeometry.shifted _ _ _).trans spelling
  rw [←h,point_eq]
  exact ⟨_,s.word a (shift b x)⟩

variable [BorelSpace X] [MeasurableSingletonClass A] [Fintype A]

theorem undo (apart : Disjoint (range (point f a u).map) (range (point f a v).map)) (b : ℕ) :
    ∃ C : Cells X, ((label u v b).pair (((s.observed meas).moved b).read C)).refines
      (words A (b+a)) := by
  let B := range (point f a u).map
  have mB : MeasurableSet B := (isCompact_range (point f a u).map.continuous).isClosed.measurableSet
  refine ⟨flag B mB,?_⟩
  intro x y hit
  obtain ⟨headEq,merged⟩ := (read_iff u v b).mp hit.1
  refine (joined b).mpr ⟨headEq,?_⟩
  have read : s.point (shift b y) ∈ (flag B mB).atPoint (s.point (shift b x)) := hit.2
  have eq : s.point (shift b y) ∈ B ↔ s.point (shift b x) ∈ B := by
    by_cases h : s.point (shift b x) ∈ B <;> simpa [flag,h] using read
  rcases cases u v merged with same|⟨xu,yv⟩|⟨xv,yu⟩
  · exact same
  · exact False.elim (disjoint_left.mp apart (eq.mpr (tail_range s xu)) (tail_range s yv))
  · exact False.elim (disjoint_left.mp apart (eq.mp (tail_range s yu)) (tail_range s xv))

end CutOverlaps.PairReader
