import CutOverlaps.PairSliceRates

/-! The information dimension of a conditional grid is read
at every large integer scale, on one full-probability set. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Information Angles Slice

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
    (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

variable {Y J : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {g : A → Action Y} {t : Presentation g J} (e : ScaleData t p)

variable [CompactSpace Y] [BorelSpace Y] [Fintype J]

def sliceDimension := (d.projected - e.projected) / d.χ

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] [CompactSpace Y] [BorelSpace Y] [Fintype J] in
theorem slice_nonneg (s : Presentation f I) (t : Presentation g J) (p : Process A)
    (L : ℕ) (x : Path A) : 0 ≤ sliceFee s t p L x :=
  bits_nonneg measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] [CompactSpace Y] [BorelSpace Y] [Fintype J] in
include e in
theorem slice_mono (s : Presentation f I) :
    ∀ᵐ x ∂p.law, Monotone (fun n => sliceFee s t p n x) := by
  filter_upwards [ae_all_iff.mpr (fun n => live (μ := p.law) e.meas (s.coding.cell 0 n))]
    with x pos
  intro i j le
  exact bit_order (pos j) (measureReal_mono ((s.coding.scales 0).nested le x))

theorem excess_nonneg (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x) :
    0 ≤ d.projected - e.projected := by
  by_contra! bad
  obtain ⟨u,lt,neg⟩ := exists_between bad
  have coarse : ∀ᶠ n : ℕ in atTop, ((0:ℕ):ℝ) ≤ n*(0:ℝ) :=
    Eventually.of_forall fun _ => by simp
  obtain ⟨x,h⟩ := (d.slice_upper e ψ mψ factor (L := fun _ => 0)
    d.positive coarse lt).exists
  obtain ⟨n,hn,pos⟩ := (h.and (eventually_gt_atTop 0)).exists
  exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr pos) neg).not_ge
    ((slice_nonneg s t p _ _).trans hn)

omit [Fintype J] in
theorem slice_grid_low {u : ℝ} (lt : u < d.sliceDimension e) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, L*u ≤ sliceFee s t p L x := by
  by_cases pos : 0 < u
  · obtain ⟨a,c,above,gap,small⟩ := ProfileArithmetic.slopes d.positive
      (show u < (d.projected - e.projected) / d.χ from lt)
    have fine : ∀ᶠ n : ℕ in atTop, n*a ≤ (⌈n*a⌉₊:ℝ) := Eventually.of_forall fun _ => Nat.le_ceil _
    have low := d.slice_lower e (L := fun n => ⌈n*a⌉₊) above fine small
    filter_upwards [low,slice_mono e s] with x hx mono
    exact ProfileArithmetic.ceil_lower mono (d.positive.trans above) pos gap hx
  exact ae_of_all _ fun x => Eventually.of_forall fun L =>
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp pos)).trans
      (slice_nonneg s t p L x)

theorem slice_grid_high (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x) {u : ℝ}
    (gt : d.sliceDimension e < u) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, sliceFee s t p L x ≤ L*u := by
  have nn := d.excess_nonneg e ψ mψ factor
  obtain ⟨a,c,pos,below,large,gap⟩ :=
    ProfileArithmetic.upper_slopes d.positive nn gt
  have coarse : ∀ᶠ n : ℕ in atTop, (⌊n*a⌋₊:ℝ) ≤ n*a :=
    Eventually.of_forall fun _ => Nat.floor_le (by positivity)
  have up := d.slice_upper e ψ mψ factor (L := fun n => ⌊n*a⌋₊) below coarse large
  filter_upwards [up,slice_mono e s] with x hx mono
  exact ProfileArithmetic.floor_upper mono pos (nn.trans_lt large) gap hx


theorem slice_grid (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x) :
    ∀ᵐ z ∂p.law.map t.point, ∀ᵐ x ∂posterior p.law t.point z,
      Tendsto (fun n : ℕ => bits ((posterior p.law t.point z).real
        ((s.coding.cell 0 n).atPoint x)) / n) atTop (𝓝 (d.sliceDimension e)) := by
  have h := almost_limit (F := sliceFee s t p) (μ := p.law)
    (fun _ => d.slice_grid_low e) (fun _ => d.slice_grid_high e ψ mψ factor)
  filter_upwards [conditional_ae e.meas h,realized (μ := p.law) e.meas] with z hz full
  filter_upwards [hz,full] with x hx same
  simpa only [sliceFee,trueFee,same] using hx


end CutOverlaps.Phase.ScaleData
