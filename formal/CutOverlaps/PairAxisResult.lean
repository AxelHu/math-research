import CutOverlaps.PairAxisSource
import CutOverlaps.PairAxisNormalize
import CutOverlaps.PairCurveResult

/-! The full invariant-curve branch on the original planar
domain. It covers both collinear real similarities and the
nonlinear case, without choosing in advance between the two. -/

noncomputable section
open Set MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {f : A → ℂ → ℂ}

theorem collinear_source (F : OpenFamily Ω f) (curve : InvariantCurve Ω (range f))
    (hom : ConjugateHomothetic Ω (range f)) (p : Process A) (hp : p.Positive) :
    History.SourceConclusion Ω f p 1 := by
  obtain ⟨r⟩ := F.homothety_model hom
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨U,h,k,C,⟨m⟩⟩ := axis_normalized F r curve i
  exact transfer F m.family C (fun j _ hz => F.words C [j] hz) p zero_le_one (m.source p hp)

theorem source (F : OpenFamily Ω f) (curve : InvariantCurve Ω (range f))
    (p : Process A) (hp : p.Positive) : History.SourceConclusion Ω f p 1 := by
  by_cases hom : ConjugateHomothetic Ω (range f)
  · exact collinear_source F curve hom p hp
  exact invariant_source F curve hom p hp

theorem curve_formula (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (f i) Ω) (inj : ∀ i, InjOn (f i) Ω)
    (compact : ∀ i, IsCompact (closure (f i '' Ω))) (sub : ∀ i, closure (f i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ z ∈ Ω, ∀ i, f i z = z)
    (curve : InvariantCurve Ω (range f)) (p : Process A) (hp : p.Positive) :
    History.SourceConclusion Ω f p 1 :=
  source (OpenFamily.of_data op conn hol inj compact sub moves) curve p hp

end CutOverlaps.Curve