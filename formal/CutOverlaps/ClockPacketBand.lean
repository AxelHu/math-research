import CutOverlaps.ClockPacketScaleBill
import CutOverlaps.PacketGainRowDiameter

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} (q : Source K)

/-- On the event T the row has logarithmic scale between a and b.
The event need not be determined by any observable. -/
structure Band (l a b : ℕ) (T : Set (Path q.A)) : Prop where
  meas : MeasurableSet T
  upper : ∀ x ∈ T, ∀ y ∈ Line.segment, ∀ z ∈ Line.segment,
    dist (composeMaps q.f l x y) (composeMaps q.f l x z) ≤ period a * dist y z
  lower : ∀ x ∈ T, ∀ y ∈ Line.segment, ∀ z ∈ Line.segment,
    dist y z ≤ (2:ℝ)^b * dist (composeMaps q.f l x y) (composeMaps q.f l x z)

theorem span (x y : ℝ) (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    dist x y ≤ 1 := by
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem grid_difference {j k : ℕ} (h : j ≤ k) :
    entropy q.paths univ (location q.model k) (location q.model j) ≤ ↑(k-j) := by
  rw [refinement_cost q.paths (location_refines q.model h),sub_le_iff_le_add',←Nat.add_sub_of_le h]
  simpa [pointPrice] using point_lipschitz q j (k-j)

theorem grid_refinement {j k : ℕ} (h : j ≤ k) (R : Cells (Path q.A)) :
    entropy q.paths univ (location q.model k) R ≤
      ↑(k-j) + entropy q.paths univ (location q.model j) R :=
  (Shared.signal q.paths _ _ (location q.model j)).trans
    (add_le_add ((entropy_mono q.paths MeasurableSet.univ _ (snd _ _)).trans
      (grid_difference q h)) le_rfl)

variable {q} {l a b : ℕ} {T : Set (Path q.A)} (B : Band q l a b T)
include B

theorem Band.close_same {x y : Path q.A} (hx : x ∈ T) (same : y ∈ (words q.A l).atPoint x) :
    |q.output x - q.output y| ≤ period a * |q.output (shift l x) - q.output (shift l y)| := by
  rw [← Real.dist_eq,← Real.dist_eq,q.unroll l x,q.unroll l y,
    maps_agree q.f l (x := y) (y := x) same]
  exact B.upper x hx _ (q.output_in _) _ (q.output_in _)

theorem Band.far_same {x y : Path q.A} (hx : x ∈ T) (same : y ∈ (words q.A l).atPoint x) :
    |q.output (shift l x) - q.output (shift l y)| ≤ (2:ℝ)^b * |q.output x - q.output y| := by
  rw [← Real.dist_eq,← Real.dist_eq,q.unroll l x,q.unroll l y,
    maps_agree q.f l (x := y) (y := x) same]
  exact B.lower x hx _ (q.output_in _) _ (q.output_in _)

theorem Band.almost_determined {R : Cells (Path q.A)} {v : ℕ} (small : v+1 ≤ a)
    (maps : q.Uniform R l (period (v+1))) :
    entropy q.paths univ (location q.model v) R ≤ three + (1 + q.paths.real Tᶜ * (v+1)) := by
  apply grid_cost q.paths B.meas _ q.output_in (location_at q.model v) R
  intro x hx y _ eq
  rw [← Real.dist_eq,q.unroll l x,q.unroll l y,Phase.finer,two_mul]
  have both := B.upper x hx _ (q.output_in (shift l x)) _ (q.output_in (shift l y))
  have near := (both.trans (mul_le_of_le_one_right (period_pos _).le
      (span _ _ (q.output_in _) (q.output_in _)))).trans
      (tolerance_anti (by exact_mod_cast small : ((v+1:ℕ):ℝ) ≤ a))
  exact (dist_triangle _ _ _).trans (add_le_add near (maps x y eq _ (q.output_in _)))

theorem Band.reliable {t k v : ℕ} (small : k+1 ≤ a) (le : k ≤ v)
    (fine : (l:ℝ)*period t ≤ period (k+1)) :
    Reliable q l t v (↑(v-k) + (three + (1 + q.paths.real Tᶜ * (k+1)))) := by
  intro F matchF
  refine (grid_refinement q le _).trans (add_le_add le_rfl (B.almost_determined small ?_))
  intro x y eq z hz
  have same : F ∘ block 0 l y = F ∘ block 0 l x := eq
  exact (q.replace_letters (k := l) x y
    (fun i => matchF _ _ (congrFun same.symm i)) z hz).trans fine

end DistinctPressure.PacketGain.Clock
