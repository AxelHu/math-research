import CutOverlaps.PacketGainListTest

/-! Recover all but a prescribed fraction of the fine entropy by
one deterministic list calculation on each nonexceptional cell. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    [Fintype Γ] [MeasurableSingletonClass Γ] [Fintype I]
    {μ : Measure Ω} [IsFiniteMeasure μ] {γ : Measure Γ} [IsProbabilityMeasure γ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}

variable [Nonempty I] {W : Cells Ω} {ε : ℝ} {E : Set Ω}

theorem observed (s : Sampling μ (W.pair H) γ ν β)
    (small : ∀ n : ℝ, 1 ≤ n → Small β (allowance n) ε)
    (known : Indexing W code) (given : W.refines F) (read : O.refines H)
    (meas : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card I:ℝ))
    (tests : ∀ D ∈ (F.pair H).parts, D ⊆ E ∨
      ∃ x : I → ℝ, Nonempty (LocalTest s V O D code x (allowance (Fintype.card I)))) :
    Observes μ W V O F code ε 6 := by
  refine uniform_test small read s.size meas rare ?_
  intro D cell
  rcases tests D cell with bad|⟨coord,⟨test⟩⟩
  · exact Or.inl bad
  have ref : (W.pair H).refines (F.pair H) :=
    ((fst _ _).trans given).pair (snd _ _)
  have stable : Stable (W.pair H) D := by
    intro z hz
    rw [← (F.pair H).eq_of_mem cell hz]
    exact ref z
  have index : Indexing (W.pair H) code := fun u v same => known u v same.1
  have num : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact Or.inr ⟨coord,⟨test.layout stable index (small _ num).pos.le (allowance_pos num).le⟩⟩

end DistinctPressure.PacketGain.Probe
