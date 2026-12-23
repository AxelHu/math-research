import CutOverlaps.PacketGainListSite

/-! Finite quantitative form of the fine-label test. All constants
are explicit. The only exceptional set here is for localization.
A separate common entropy flag is constructed inside the proof. -/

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

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {ε : ℝ} {E : Set Ω}

theorem listed_test (s : Sampling μ (W.pair H) γ ν β)
    (q : Gate f s.screen.label N V C) (l : ShortTails ν tail N B β)
    (live : 0 < N) (pc : 0 < C) (nn : 0 ≤ L) (rate : (2:ℝ)^L ≤ C)
    (inside : ∀ y, tail y ∈ Line.segment) (meas : Measurable tail)
    (marks : ∀ y, s.screen.angle y = scalar N (q.read tail y))
    (size : 2*d.maximum*C^3 ≤ b)
    (price : singleCost d C L (Fintype.card I) ≤ c)
    (limit : listSize V b B c * tolerance s.screen.t ≤
      allowance (Fintype.card I)/Fintype.card I)
    (small : ∀ n : ℝ, 1 ≤ n → Small β (allowance n) ε)
    (known : Indexing W code) (given : W.refines F) (read : O.refines H)
    (marked : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card I:ℝ))
    (sites : ∀ D ∈ (F.pair H).parts, D ⊆ E ∨ Nonempty (Site s q tail Q O D code L)) :
    Observes μ W Q O F code ε 6 := by
  refine observed s small known given read marked rare ?_
  intro R cell
  rcases sites R cell with bad | site
  · exact Or.inl bad
  obtain ⟨p⟩ := site
  exact Or.inr ⟨_,⟨p.test d live pc nn rate inside meas l marks size price limit⟩⟩

end DistinctPressure.PacketGain.Probe
