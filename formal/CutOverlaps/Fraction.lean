import CutOverlaps.CellsKnown

/-! Conditional fractions on finite cells and their scores. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Cells Ω) (U : Set Ω)

def fraction (x : Ω) : ℝ := μ.real (Y.atPoint x ∩ U) / μ.real (Y.atPoint x)

def chance (x : Ω) : ℝ := fraction μ Y (X.atPoint x) x

theorem fraction_known : Y.Known (fraction μ Y U) := by
  intro x y hy
  rw [fraction,fraction,Y.stable hy]

theorem chance_known : (Y.pair X).Known (chance μ X Y) := by
  intro x y hy
  rw [chance,chance,X.stable hy.2]
  exact fraction_known μ Y _ _ _ hy.1

theorem fraction_nonneg (x : Ω) : 0 ≤ fraction μ Y U x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem fraction_sum (x : Ω) [IsFiniteMeasure μ] :
    ∑ V ∈ X.parts, fraction μ Y V x ≤ 1 := by
  unfold fraction
  rw [←Finset.sum_div,X.mass_sum μ (Y.meas x)]
  exact div_self_le_one _

variable [IsFiniteMeasure μ]

theorem fraction_le_one (x : Ω) : fraction μ Y U x ≤ 1 := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real (Y.atPoint x)) with e|p
  · simp [fraction,←e]
  exact (div_le_iff₀ p).mpr (by rw [one_mul]; exact measureReal_mono inter_subset_left)

theorem live_chance : ∀ᵐ x ∂μ, 0 < chance μ X Y x := by
  filter_upwards [Angles.live_ae μ (Y.pair X),Angles.live_ae μ Y] with x h k
  exact div_pos h k

theorem score_chance {x : Ω} (pos : 0 < μ.real ((Y.pair X).atPoint x)) :
    score μ univ X Y x = bits (chance μ X Y x) := by
  have h := pos.trans_le (measureReal_mono (Y.fst X x))
  change 0 < μ.real (Y.atPoint x ∩ X.atPoint x) at pos
  simp only [score,pointCost,univ_inter,pair,chance,fraction,bits,Real.log_div pos.ne' h.ne']
  ring

theorem score_nonnegative : ∀ᵐ x ∂μ, 0 ≤ score μ univ X Y x := by
  filter_upwards [Angles.live_ae μ (Y.pair X)] with x h
  rw [score_chance μ X Y h]
  exact bits_nonneg (fraction_nonneg μ Y _ x) (fraction_le_one μ Y _ x)

end CutOverlaps.Cells
