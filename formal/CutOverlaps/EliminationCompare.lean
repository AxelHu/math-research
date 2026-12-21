import CutOverlaps.EliminationTrace

/-! Exact entropy rate by comparison with a complex enlargement.
No quantitative hypothesis is imposed outside the interval. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Enclosure
open Components Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ} {r : Realized f I Unit}
    (e : Enclosure r)

include e

theorem algebraic_equality (letters : Elimination.RealLetters f I)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive) (thin : r.observation.ratio p < 1)
    (sampling : FiniteAngles p r.observation (modulus ℝ)) :
    rateOf r.system.inner p = r.observation.projectionEntropy p := by
  obtain ⟨g,J,q,h⟩ := e.compare inter inv
  have t := h.toAligned
  have c := line_compact compact
  have forward := t.trace.forward inv
  have slope := t.trace.derivative e.slope
  have small := fun a x hx => (slope a x hx).2
  obtain ⟨df⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv e.analytic (fun a x hx => by rw [Real.norm_eq_abs]; exact (e.slope a x hx).2)
  obtain ⟨dg⟩ := Distortion.analytic q.system c (t.inside.trans q.system.sub)
    forward t.trace.hol small
  have deficit : q.observation.ratio p < Fintype.card Unit := by
    rw [t.ratio df dg,Fintype.card_unit,Nat.cast_one]
    exact thin
  have moving : Avoid.Moving q.system.inner := by
    rintro ⟨z,fix⟩
    let w := Classical.arbitrary (Path A)
    have mem : (z:ℂ) ∈ line I := by
      rw [←q.observation.pinned q.system.shrinking fix w,t.point]
      exact ⟨_,r.coded w,rfl⟩
    exact t.trace.moves moves ⟨z,mem,fun a => congrArg Subtype.val (fix a)⟩
  have eq := (letters.seed t).equality hp t.connected moving (Distortion.standard_line _)
    deficit ((t.angles p).mpr sampling)
  rwa [t.rate,t.entropy df dg] at eq

end CutOverlaps.Lift.Enclosure
