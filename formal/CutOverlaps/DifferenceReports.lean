import CutOverlaps.DifferenceSchwarz

/-! Ordinary exponential reports at the intrinsic entropy
slope. Apart from the basic analytic, coding and process data,
only the strict dimension deficit and finite angular sampling
are used. No first-return premise occurs here. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components Phase Angles Geometric

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype A] [Fintype K] {g : A → ℂ → ℂ}
    {I J : Set ℂ} {r : RegularSystem g I J} [CompactSpace I]
    {s : Presentation r.inner K} {p : Process A} {f : Angles.Readout ℂ K}

theorem source (hp : p.Positive) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s)
    (thin : s.ratio p < Fintype.card K) (angles : FiniteAngles p s f) :
    Signal.Source r.inner p (s.projectionEntropy p) := by
  obtain ⟨d⟩ := r.distortion (isCompact_iff_compactSpace.mpr inferInstance)
  let z := s.point (Classical.arbitrary _)
  have plans := Guarded.from_angles d standard thin angles (witnesses s d moves z)
  exact Guarded.source s d p moves (Guarded.plans_sites s p hp plans)

theorem ordinary (hp : p.Positive) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s)
    (thin : s.ratio p < Fintype.card K) (angles : FiniteAngles p s f) :
    OrdinaryReports r.inner p (s.projectionEntropy p) :=
  (source hp moves standard thin angles).ordinary

end CutOverlaps.Interpolate
