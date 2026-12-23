import CutOverlaps.PlaceSelectMeshTarget

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

open DistinctPressure

namespace Shield

variable {M j t : ℕ} {Y B : Type*} [MetricSpace B] (f : Y → B)

/-- Collisions among the complete products are possible. Use the finite
image with its honest metric, and put the labels back on the arrays. -/
def cluster (M j t : ℕ) (y : Y) : B :=
  (Scale.label (period t / (M:ℝ)^j) (Set.rangeFactorization f y)).val

theorem cluster_close {x y : Y} (near : dist (f x) (f y) ≤ period t/(M:ℝ)^j) :
    cluster f M j t x = cluster f M j t y :=
  congrArg Subtype.val (Scale.close_label (x := Set.rangeFactorization f x)
    (y := Set.rangeFactorization f y) near)

theorem cluster_diameter [Fintype Y] (live : 1 ≤ M) (short : Fintype.card Y ≤ M^j)
    {x y : Y} (eq : cluster f M j t x = cluster f M j t y) :
    dist (f x) (f y) ≤ period t := by
  letI := (Set.finite_range f).fintype
  have card : Fintype.card (range f) ≤ Fintype.card Y :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  have mass : (Fintype.card (range f):ℝ) ≤ (M:ℝ)^j := by exact_mod_cast card.trans short
  have pos : 0 < (M:ℝ)^j := pow_pos (Nat.cast_pos.mpr live) _
  have nn := div_nonneg (period_pos t).le pos.le
  exact (Scale.label_diameter (x := Set.rangeFactorization f x)
    (y := Set.rangeFactorization f y) nn (Subtype.ext eq)).trans
      ((mul_le_mul_of_nonneg_right mass nn).trans_eq (mul_div_cancel₀ _ pos.ne'))

theorem cluster_gap (live : 1 ≤ M) {x y : Y} (ne : cluster f M j t x ≠ cluster f M j t y) :
    2 * period (t+M*j+1) < dist (f x) (f y) := by
  by_contra! low
  apply ne
  apply cluster_close
  refine low.trans ?_
  have h := CutOverlaps.History.Trial.GuardPower.fine (n := j) (p := M) (y := (t:ℝ))
    (show 1 ≤ (M:ℝ) by exact_mod_cast live) (le_refl (M:ℝ))
  rw [CutOverlaps.History.Trial.GuardPower.index,Nat.ceil_natCast] at h
  simpa only [div_eq_inv_mul,period] using h

end Shield

end CutOverlaps.History.Sets
