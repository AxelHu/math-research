import CutOverlaps.PacketGainListGate

/-! A fixed tag consists only of a loss level and a dyadic
interval in the fresh input. All candidates with that tag have
close derivative observations, within the same auxiliary label. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

namespace Gate
variable {q : Gate f label N V C}

omit [MeasurableSpace Y] in
theorem PairTest.same_tag (p : q.PairTest J P k W M L ρ)
    (inside : ∀ z, tail z ∈ Line.segment) {g h : Γ} (same : h ∈ label.atPoint g)
    {y z w : Y}
    (first : dist (q.forecast tail J g y) (q.forecast tail P g z) < ρ)
    (second : dist (q.forecast tail J h y) (q.forecast tail P h w) < ρ)
    (tag : child tail N k (q.level g) z = child tail N k (q.level h) w) :
    |q.read tail y g - q.read tail y h| ≤
      cost d.maximum (d.rate / Real.log 2) M L W * period N := by
  obtain ⟨level,interval⟩ := Prod.mk.inj tag
  rw [← level] at interval
  have size : q.size k h = q.size k g := by rw [Gate.size,Gate.size,level]
  have band := p.bands h (tail y) (inside y)
  rw [size] at band
  have inputs : dist (tail z) (tail w) ≤ q.size k g * period N := by
    rw [Real.dist_eq,Gate.size,← period_sum]
    exact Phase.close interval
  exact Probe.compare d p.spell (q.spell g) (q.spell h) (inside y) (inside z) (inside w)
    (period_pos _) (q.size_le p.room g) p.short p.lower p.upper
    (p.bands g (tail y) (inside y)) band first second inputs
    (q.near g h same _ (inside y)) (p.localize g h same _ (inside y))

end Gate
end DistinctPressure.PacketGain.Probe
