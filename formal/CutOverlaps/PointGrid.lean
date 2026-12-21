import CutOverlaps.GridRounding

/-! Almost sure entropy dimension from finite readings, using
the exact path coding. No pointwise dimension theorem is assumed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

omit [Fintype A] [MeasurableSingletonClass A] [CompactSpace I] [Nonempty A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem surprise_monotone :
    ∀ᵐ x ∂p.law, Monotone (fun n => s.surprise p n x) := by
  filter_upwards [ae_all_iff.mpr (fun n => Angles.live_ae p.law (s.coding.cell 0 n))]
    with x live
  intro i j le
  simp only [surprise,one_score]
  exact bit_order (live j) (measureReal_mono ((s.coding.scales 0).nested le x))

include d live sub in
theorem grid_point_lower {t : ℝ} (lt : t < s.ratio p) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, L*t ≤ s.surprise p L x := by
  by_cases ht : 0 < t
  · have pos := s.lyapunov_positive d live sub p
    obtain ⟨a,c,above,gap,small⟩ := ProfileArithmetic.slopes pos
      (show t < s.projectionEntropy p / s.lyapunov p from lt)
    have fine : ∀ᶠ n : ℕ in atTop, n*a ≤ (⌈n*a⌉₊:ℝ) := Eventually.of_forall fun _ => Nat.le_ceil _
    have low := s.fine_slope d live sub p (L := fun n => ⌈n*a⌉₊) above fine small
    filter_upwards [low,s.surprise_monotone p] with x hx mono
    exact ProfileArithmetic.ceil_lower mono (pos.trans above) ht gap hx
  refine ae_of_all _ fun x => Eventually.of_forall fun L => ?_
  rw [surprise,one_score]
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp ht)).trans
    (bits_nonneg measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))

include d live sub in
theorem grid_point_upper {t : ℝ} (gt : s.ratio p < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, s.surprise p L x ≤ L*t := by
  have nn := (s.projection_bounds p).1
  obtain ⟨a,c,pos,below,large,gap⟩ :=
    ProfileArithmetic.upper_slopes (s.lyapunov_positive d live sub p) nn gt
  have coarse : ∀ᶠ n : ℕ in atTop, (⌊n*a⌋₊:ℝ) ≤ n*a :=
    Eventually.of_forall fun _ => Nat.floor_le (by positivity)
  have up := s.coarse_slope d live sub p (L := fun n => ⌊n*a⌋₊) below coarse large
  filter_upwards [up,s.surprise_monotone p] with x hx mono
  exact ProfileArithmetic.floor_upper mono pos (nn.trans_lt large) gap hx

include d live sub in
theorem almost_grid :
    ∀ᵐ x ∂p.law, Tendsto (fun L : ℕ =>
      bits (p.law.real ((s.coding.cell 0 L).atPoint x)) / L) atTop (𝓝 (s.ratio p)) := by
  have h := almost_limit (μ := p.law) (F := fun L => s.surprise p L)
    (fun _ => s.grid_point_lower d live sub p)
    (fun _ => s.grid_point_upper d live sub p)
  simpa only [surprise,one_score] using h

end CutOverlaps.Phase.Presentation
