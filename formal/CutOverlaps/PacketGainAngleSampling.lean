import CutOverlaps.PacketGainAngleBudget

/-! The two sampling identities are a local product law and a
large entropy for the one-dimensional derivative grid. The gate
and its auxiliary label precede all choices of test cells. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

variable {I : Type*} [Fintype I] {U : Set I} {lo hi : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Γ] [MeasurableSingletonClass Γ]
    [Nonempty I] {γ : Measure Γ} {μ : Measure Ω} {code : Ω → I} {D : Set Ω}
    {W H O Q F : Cells Ω} {s : Sampling μ (W.pair H) γ ν β}
    {q : Gate f s.screen.label N V C}

variable {aε θ : ℝ} (a : Accuracy aε θ)
    (g : Gate f label N V C)
    (bound : Budget d a C L N V B (Fintype.card I))
    (pc : 0 ≤ C) (inside : ∀ y, tail y ∈ Line.segment)
    (meas : Measurable tail)
    (rich : ∀ y, (1-a.η)*N ≤ entropy γ univ (scalar N (g.read tail y)) label)

structure Fresh (μ : Measure Ω) (P : Cells Ω) (γ : Measure Γ) (ν : Measure Y) where
  sample : Ω → Γ × Y
  measurable : Measurable sample
  law : ∀ z, ∀ E : Set (Γ × Y), MeasurableSet E →
    μ.real (sample ⁻¹' E ∩ P.atPoint z) = (γ.prod ν).real E * μ.real (P.atPoint z)

variable (fresh : Fresh μ (W.pair H) γ ν)

def prepare : Sampling μ (W.pair H) γ ν a.β where
  sample := fresh.sample
  measurable := fresh.measurable
  law := fresh.law
  screen := g.screen bound pc inside rich
  measurable_mark := Screen.measurable _ (scalar_meas N (g.read tail) (g.measure_read meas))

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {E : Set Ω}

theorem observe (live : 0 ≤ L) (rate : (2:ℝ)^L ≤ C)
    (lists : ShortTails ν tail N B a.β)
    (known : Indexing W code) (given : W.refines F) (read : O.refines H)
    (marked : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card I:ℝ))
    (sites : ∀ D ∈ (F.pair H).parts, D ⊆ E ∨
      Nonempty (Site (prepare d a g bound pc inside meas rich fresh) g tail Q O D code L)) :
    Observes μ W Q O F code aε 6 := by
  obtain ⟨b,c,size,price,limit⟩ := bound.boxes
  have positive := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le rate
  exact listed_test d (prepare d a g bound pc inside meas rich fresh) g lists
    bound.positive positive live rate inside meas (fun _ => rfl)
    size price limit a.loss known given read marked rare sites

end DistinctPressure.PacketGain.Probe
