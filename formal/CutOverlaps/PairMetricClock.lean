import CutOverlaps.DyadicBalls

/-! A pointwise scale and two distance comparisons suffice for
the pointwise information argument. In particular the maps can
act on an arbitrary compact metric space with finite readings. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase

open Components Cells Information Angles
variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}

structure ScaleData (s : Presentation f I) (p : Process A) where
  meas : Measurable s.point
  inj : ∀ a, Function.Injective (f a).map
  χ : ℝ
  positive : 0 < χ
  scale : ℕ → Path A → ℝ
  pos : ∀ n x, 0 < scale n x
  rate : ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => bits (scale n x) / n) atTop (𝓝 χ)
  M : ℝ
  big : 0 < M
  lower : ∀ n x y, block 0 n y = block 0 n x →
    scale n x * dist (s.point (shift n x)) (s.point (shift n y)) ≤
      M * dist (s.point x) (s.point y)
  upper : ∀ n x y, block 0 n y = block 0 n x →
    dist (s.point x) (s.point y) ≤ M * scale n x * dist (s.point (shift n x)) (s.point (shift n y))

namespace ScaleData

variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

def projected := (s.observed d.meas).projection p

def dimension := d.projected / d.χ

omit [Fintype I] in
theorem proj_nonnegative : 0 ≤ d.projected := s.projection_nonneg d.meas d.inj p

omit [Fintype I] in
theorem nonnegative : 0 ≤ d.dimension := div_nonneg d.proj_nonnegative d.positive.le

omit [CompactSpace X] [BorelSpace X] [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem recover {n j L : ℕ} {r : ℝ} {x y : Path A}
    (fine : bits (d.scale n x) + j ≤ L) (sep : 2*d.M*period j < r)
    (eq : block 0 n y = block 0 n x) (cell : y ∈ (s.coding.cell 0 L).atPoint x) :
    dist (s.point (shift n x)) (s.point (shift n y)) < r :=
  Presentation.recovered d.big.le (d.pos n x) (Presentation.derivative_reverse (d.pos n x) le_rfl)
    fine sep (s.lower x y _ (period_pos _).le (Coding.within_of_cell cell)) (d.lower _ _ _ eq)

omit [CompactSpace X] [BorelSpace X] [Nonempty A] [Fintype A] [MeasurableSingletonClass A] [Fintype I] in
theorem fast {n L : ℕ} {x : Path A} (fine : (L:ℝ) + bits (1/(2*d.M)) ≤ bits (d.scale n x)) :
    s.fast n L x := by
  intro y eq
  exact (d.upper n x y eq).trans (mul_le_mul_of_nonneg_right
    (Presentation.derivative_test d.big (d.pos _ _) fine) dist_nonneg)

end ScaleData
end CutOverlaps.Phase
