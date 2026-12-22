import CutOverlaps.PairCurveNormalize
import CutOverlaps.PairCurveSource
import CutOverlaps.PairCurveTransfer

/-! Original-domain formula in the nonlinear real-multiplier
case. The source, functions, product identities and Lyapunov
exponent are those of the original one-step system. -/

noncomputable section
open Set MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {f : A → ℂ → ℂ}

theorem nonlinear_source (F : OpenFamily Ω f) (R : AllReal Ω f)
    (nh : ¬ ConjugateHomothetic Ω (range f)) (p : Process A) (hp : p.Positive) :
    History.SourceConclusion Ω f p 1 := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨U,h,k,C,m,_⟩ := normalized F R nh i
  exact transfer F m.family C (fun j _ hz => F.words C [j] hz) p zero_le_one (m.source p hp)

theorem invariant_source (F : OpenFamily Ω f) (curve : InvariantCurve Ω (range f))
    (nh : ¬ ConjugateHomothetic Ω (range f)) (p : Process A) (hp : p.Positive) :
    History.SourceConclusion Ω f p 1 :=
  nonlinear_source F (F.real_iff.mpr (Or.inl curve)) nh p hp

end CutOverlaps.Curve