import CutOverlaps.PacketGainListMatch

/-! Deterministic derivative-cell list for a wrong proposal,
uniform over the exact tail value and the auxiliary gate label. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

def listSize (V b B c : ℕ) := (V+1)*((2*b+1)*B)*(2*c+1)

namespace Gate

variable [Fintype Γ] [MeasurableSingletonClass Γ] {γ : Measure Γ}
    {screen : Screen γ Y (β/2)} {q : Gate f screen.label N V C}

theorem PairTest.compatible (p : q.PairTest J P k W M L ρ)
    (inside : ∀ z, tail z ∈ Line.segment) (l : ShortTails ν tail N B β)
    (marks : ∀ y, screen.angle y = scalar N (q.read tail y))
    (size : 2*d.maximum*M ≤ b)
    (price : cost d.maximum (d.rate / Real.log 2) M L W ≤ c)
    {ε : ℝ} (limit : listSize V b B c * tolerance screen.t ≤ ε) :
    screen.compatible (possible (q.forecast tail J) (q.forecast tail P) ρ
      (l.loaded q.level k)) ε := by
  intro y a
  let ok := possible (q.forecast tail J) (q.forecast tail P) ρ (l.loaded q.level k)
  let Q := screen.label.atPoint a ∩ cols ok y
  let hit := fun g tag => ∃ z : Y, child tail N k (q.level g) z = tag ∧
    dist (q.forecast tail J g y) (q.forecast tail P g z) < ρ
  obtain ⟨tags,count,list⟩ := l.tags k V b y
  have included : ∀ g ∈ Q, ∃ j ∈ tags, hit g j := by
    rintro g ⟨_,z,seen,near⟩
    have close := p.witness d (inside y) (inside z) g near
    have large := close.trans (mul_le_mul_of_nonneg_right size (period_pos _).le)
    exact ⟨_,list _ (q.high g) z seen large,z,rfl,near⟩
  have short : ∀ g ∈ Q, ∀ h ∈ Q, ∀ j, hit g j → hit h j →
      |q.read tail y g - q.read tail y h| ≤ c*period N := by
    rintro g hg h hh j ⟨z,tag,near⟩ ⟨w,tag',near'⟩
    have same : h ∈ screen.label.atPoint g := by rw [screen.label.stable hg.1]; exact hh.1
    exact (p.same_tag d inside same near near' (tag.trans tag'.symm)).trans
      (mul_le_mul_of_nonneg_right price (period_pos _).le)
  obtain ⟨L,bound,all⟩ := Probe.cover (q.read tail y) Q hit tags included short
  have cards := bound.trans (Nat.mul_le_mul_right (2*c+1) count)
  refine ⟨L,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cards)
    (tolerance_pos screen.t).le).trans limit,?_⟩
  intro g same good
  rw [marks]
  exact all g ⟨same,good⟩

end Gate
end DistinctPressure.PacketGain.Probe
