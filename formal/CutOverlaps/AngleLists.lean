import CutOverlaps.AngleAtoms

/-! Conditioned on the spelling label, a compatible proposal can
use only its listed derivative cells. Discarding the common flag
makes each such cell cheap. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Angles
open Components Cells

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Cells Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} {t ε : ℝ}

def Listed (X Y : Cells Ω) (E : Set Ω) (t ε : ℝ) : Prop :=
  ∀ x, ∃ s : Finset (Set Ω), s.card * tolerance t ≤ ε ∧
    ∀ y ∈ Y.atPoint x, y ∈ E → X.atPoint y ∈ s

theorem Listed.small (h : Listed X Y E t ε) (mE : MeasurableSet E) :
    μ.real (E \ heavy μ X Y t) ≤ ε := by
  let A := E \ heavy μ X Y t
  have mA := mE.diff (heavy_measurable μ X Y t)
  have one : ∑ U ∈ Y.parts, μ.real U = 1 := by
    simpa only [univ_inter,probReal_univ] using Y.mass_sum μ MeasurableSet.univ
  refine le_trans ?_ (show ε * (∑ U ∈ Y.parts, μ.real U) ≤ ε by rw [one,mul_one])
  rw [←Y.mass_sum μ mA,Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨x,hx⟩ := Y.represented hU
  obtain ⟨s,cost,listed⟩ := h x
  rw [hx] at listed
  have row (V : Set Ω) (hV : V ∈ X.parts) :
      μ.real ((A ∩ U) ∩ V) ≤ if V ∈ s then tolerance t * μ.real U else 0 := by
    rcases ((A ∩ U) ∩ V).eq_empty_or_nonempty with zero|⟨y,⟨⟨hy,light⟩,inU⟩,inV⟩
    · rw [zero,measureReal_empty]
      split
      · exact mul_nonneg (tolerance_pos _).le measureReal_nonneg
      exact le_rfl
    have found := listed y inU hy
    have price : μ.real (Y.atPoint y ∩ X.atPoint y) ≤ tolerance t * μ.real (Y.atPoint y) :=
      not_lt.mp light
    rw [Y.eq_of_mem hU inU,X.eq_of_mem hV inV] at price
    rw [X.eq_of_mem hV inV] at found
    rw [if_pos found]
    exact (measureReal_mono (show (A ∩ U) ∩ V ⊆ U ∩ V from fun _ hz => ⟨hz.1.2,hz.2⟩)).trans price
  rw [←X.mass_sum μ (mA.inter (Y.part_meas hU))]
  refine (Finset.sum_le_sum row).trans ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  have count : (X.parts.filter (fun V => V ∈ s)).card ≤ s.card :=
    Finset.card_le_card fun _ hz => (Finset.mem_filter.mp hz).2
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (tolerance_pos _).le).trans cost)
    measureReal_nonneg

end CutOverlaps.Angles
