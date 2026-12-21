import CutOverlaps.HeightLaw

/-! An exponential upper bound on the logarithmic two-domain
height of every nonzero contrast removes the need for any
first-return estimate. The true distances themselves may be
arbitrarily small. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Angles Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] [CompactSpace J] {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout ℂ K}
    {p : Process A}

theorem HeightGrowth.unrestricted (growth : HeightGrowth r) (hp : p.Positive)
    (conn : IsPreconnected I) (moving : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) (θ : ℝ) :
    Nonempty (Law ℕ p s θ 0) := by
  obtain ⟨a,ha,wide⟩ := growth
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace I)
  let u := s.point (Classical.arbitrary _)
  have live : I.Nonempty := ⟨_,u.property⟩
  have forward (i) : MapsTo (g i) I I := fun _ h => r.forward i (r.sub h)
  have moves : ¬ ∃ x ∈ I, ∀ i, g i x = x := by
    rintro ⟨x,hx,fixed⟩
    exact moving ⟨⟨x,hx⟩,fun i => Subtype.ext (fixed i)⟩
  obtain ⟨price,positive,off⟩ := Zeros.off_discs r conn live
  obtain ⟨H,_,L,hL,loc⟩ := (off (a+3)).uniform positive p hp compact live
    (Subset.refl _) forward (r.strict_derivative compact) moves
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨B,base,bounded⟩ := outer_bound r.extension
  obtain ⟨D₀,high⟩ := exists_nat_gt (max (width A) (1+L*(1+B)))
  have enough := max_le_iff.mp high.le
  obtain ⟨d⟩ := r.distortion compact
  have prof := s.entropy_profile d live (Subset.refl _) p
  have nn : 0 ≤ s.ratio p :=
    div_nonneg (s.projection_bounds p).1 (s.lyapunov_positive d live (Subset.refl _) p).le
  obtain ⟨e⟩ := choose_exponents nn thin
  obtain ⟨W,hW,pay⟩ := e.budgets (rare A)
  choose B₀ uniform using d.bands s (Subset.refl _) u.property standard
  obtain ⟨experiment⟩ := sampling.angular.law (θ := θ) (R := H) (D₀ := D₀)
    (L₀ := L) (W := W) (x := u) d u.property moves compact conn (Subset.refl _)
    (Subset.refl _) ha e B₀
  have probes := ((experiment.taylor uniform).packed.angles prof hW (pay _ _)).probes
  exact ⟨probes.unrestricted ha wide loc base hL enough.1 enough.2 bounded⟩

theorem HeightGrowth.equality (growth : HeightGrowth r) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  obtain ⟨θ,_,use⟩ := rate_from_products ℕ p hp r.inner r.extension s
  obtain ⟨tests⟩ := growth.unrestricted hp conn moves standard thin sampling θ
  have ordinary := Interpolate.ordinary hp moves standard thin sampling
  exact le_antisymm ((use _ ordinary).1 tests) (s.projection_bounds p).2

end CutOverlaps.Geometric
