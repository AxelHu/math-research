import CutOverlaps.CircleGrowth

/-! No first-return input is required under the algebraic
degree condition on equal-length differences. -/

noncomputable section
open Set Metric Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Barrier
open Components Geometric Phase Growth

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] {r : RegularSystem g I J} {s : Presentation r.inner K}
    {f : Angles.Readout ℂ K} {p : Process A}

theorem Differences.equality {U : Set ℂ} (eq : Differences g U) (openU : IsOpen U)
    (inside : I ⊆ U) (sub : U ⊆ J) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace I)
  obtain ⟨V,a,v,spread⟩ := exterior r compact conn live openU inside sub
  letI : CompactSpace V := isCompact_iff_compactSpace.mp v.compact
  have growth := eq.growth r sub v spread
  have low := (new_ratio (r := r) (s := s) (p := p) v).trans_lt thin
  have active : Avoid.Moving v.inner := moves
  have std : Distortion.Standard (r := v) f s := new_standard (r := r) (s := s) v standard
  have exp := new_experiment (r := r) (s := s) v sampling
  have eq := HeightGrowth.equality (r := v) (s := s) (f := f) (p := p)
    growth hp conn active std low exp
  exact eq.trans (new_entropy (r := r) (s := s) (p := p) v)

end CutOverlaps.Barrier
