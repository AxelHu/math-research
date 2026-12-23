import CutOverlaps.HistoryScanVisible

/-! The entropy increment costs information only over the
prefix under consideration, uniformly in the starting scale. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {a b u v : ℕ} {T : Set (Path q.R)} (B : Band q φ I l a b T)
include p B

theorem Band.close_same {x y : Path q.R} (hx : x ∈ T)
    (same : y ∈ (CutOverlaps.words q.R l).atPoint x) :
    dist (q.point φ x) (q.point φ y) ≤
      period a * dist (q.point φ (shift l x)) (q.point φ (shift l y)) := by
  rw [q.unroll p l x,q.unroll p l y,
    maps_agree (q.map φ) l (x := y) (y := x) same]
  exact B.upper x hx _ (q.point_mem p _) _ (q.point_mem p _)

theorem Band.far_same {x y : Path q.R} (hx : x ∈ T)
    (same : y ∈ (CutOverlaps.words q.R l).atPoint x) :
    dist (q.point φ (shift l x)) (q.point φ (shift l y)) ≤
      (2:ℝ)^b * dist (q.point φ x) (q.point φ y) := by
  rw [q.unroll p l x,q.unroll p l y,
    maps_agree (q.map φ) l (x := y) (y := x) same]
  exact B.lower x hx _ (q.point_mem p _) _ (q.point_mem p _)

theorem Band.following (u d : ℕ) :
    entropy q.paths univ (q.location p (u+(a+d)))
      ((CutOverlaps.words q.R l).pair (Grid.moved (q.location p u) l)) ≤
        ((d:ℝ)+3)*2 + (1+q.paths.real Tᶜ*((a:ℝ)+d+3)*2) := by
  have eq (j : ℕ) : ((j:ℝ)+3) = ((j+1:ℕ):ℝ)+2 := by push_cast;ring
  rw [eq d,←Nat.cast_add,eq (a+d)]
  refine except q p B.meas (Nat.succ_pos d) _ ?_ ?_
  · intro x y h
    rw [pow_succ',mul_assoc,Clock.shift_period (Nat.le_add_left _ _),Nat.add_sub_cancel]
    exact (q.forward_prefix p h.1).trans (q.size p h.2)
  intro x hx y _ h
  rw [←Nat.add_assoc,pow_succ',mul_assoc,Clock.shift_period (Nat.le_add_left _ _),
    Nat.add_sub_cancel,Clock.split_period,mul_comm (period u),mul_left_comm]
  exact (B.close_same p hx h.1).trans
    (mul_le_mul_of_nonneg_left (q.size p h.2) (period_pos _).le)

theorem Band.increment (u d : ℕ) :
    pointPrice q p (u+(a+d)) - pointPrice q p u ≤
      l * q.limit p + (((d:ℝ)+3)*2 + (1+q.paths.real Tᶜ*((a:ℝ)+d+3)*2)) := by
  have h := Shared.signal q.paths (q.location p (u+(a+d))) (CutOverlaps.words q.R l)
    (Grid.moved (q.location p u) l)
  rw [fresh_grid] at h
  linarith only [h,visible q p l (u+(a+d)),B.following p u d]

end CutOverlaps.History.Sets.Scan
