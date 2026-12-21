import CutOverlaps.DyadicSet

/-! Exact dimensionality of the law of the actual point in
the ambient real or complex space. Only the contraction and
distortion hypotheses enter, alongside the process assumption. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

def imageLaw : Measure 𝕜 := p.law.map (Subtype.val ∘ s.point)

omit [Fintype K] in
theorem image_probability : IsProbabilityMeasure (s.imageLaw p) :=
  Measure.isProbabilityMeasure_map (measurable_subtype_coe.comp s.on_core).aemeasurable

omit [Fintype K] in
theorem image_ball (x : Path A) (L : ℕ) :
    (s.imageLaw p).real (Metric.ball (s.point x : 𝕜) (period L)) =
      p.law.real (s.nearBall x L) := by
  rw [imageLaw,measureReal_def,Measure.map_apply
    (measurable_subtype_coe.comp s.on_core) Metric.isOpen_ball.measurableSet]
  rfl

include d live sub in
theorem exact_point :
    Ball.Exact (s.imageLaw p) (s.ratio p) := by
  letI := s.image_probability p
  refine Ball.exact_of_dyadic _ _ (div_nonneg (s.projection_bounds p).1
    (s.lyapunov_positive d live sub p).le) ?_
  have h := Ball.measurable_dyadic (s.imageLaw p) (s.ratio p)
  apply (ae_map_iff (μ := p.law) (measurable_subtype_coe.comp s.on_core).aemeasurable h).mpr
  filter_upwards [s.balls_positive p,s.dyadic_balls d live sub p] with x pos lim
  change Ball.Dyadic (s.imageLaw p) (s.ratio p) (s.point x : 𝕜)
  simp only [Ball.Dyadic,s.image_ball p]
  exact ⟨pos,lim⟩

end CutOverlaps.Phase.Presentation
