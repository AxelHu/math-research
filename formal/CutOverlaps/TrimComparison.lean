import CutOverlaps.TrimProbability

/-! Every allowed word retains at least one half of its mass.
The comparison after normalization is at the level of words, as
the two path measures need not dominate one another in reverse. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid

variable {Ω : Type*} [MeasurableSpace Ω] {A G B : Set Ω}
    {μ P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {W H : Cells Ω} {β : ℝ}

theorem Regular.mass (d : Regular μ W H A G B β)
    (large : 1/2 ≤ P.real A)
    (same : ∀ x, P.real (W.atPoint x) = μ.real (W.atPoint x)) :
    1/4 ≤ μ.real (trim μ W H A G B β) := by
  rw [matched_cells d.mA d.fixedA same] at large
  linarith only [d.volume,large]

theorem Regular.reverse (d : Regular μ W H A G B β)
    (large : 1/2 ≤ P.real A)
    (same : ∀ x, P.real (W.atPoint x) = μ.real (W.atPoint x)) (x : Ω) :
    (ProbabilityTheory.cond P A).real (W.atPoint x) ≤
      4 * (ProbabilityTheory.cond μ (trim μ W H A G B β)).real (W.atPoint x) := by
  let T := trim μ W H A G B β
  have a : 0 < P.real A := lt_of_lt_of_le (by norm_num) large
  have t : 0 < μ.real T := lt_of_lt_of_le (by norm_num) (d.mass large same)
  have tu : μ.real T ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ T)
  rw [conditional_real _ d.mA,conditional_real _ d.trim_measurable]
  rcases (A ∩ W.atPoint x).eq_empty_or_nonempty with z|⟨y,hy⟩
  · rw [z,measureReal_empty,zero_div]
    exact mul_nonneg (by norm_num) (div_nonneg measureReal_nonneg t.le)
  have hi : P.real (A ∩ W.atPoint x) / P.real A ≤ 2 * μ.real (W.atPoint x) := by
    apply (div_le_iff₀ a).mpr
    refine (measureReal_mono inter_subset_right).trans ?_
    rw [same]
    linarith only [mul_le_mul_of_nonneg_left large
      (show 0 ≤ μ.real (W.atPoint x) from measureReal_nonneg)]
  have lo : μ.real (T ∩ W.atPoint x) ≤ μ.real (T ∩ W.atPoint x) / μ.real T :=
    (le_div_iff₀ t).mpr (mul_le_of_le_one_right measureReal_nonneg tu)
  have k := d.word hy.1
  rw [W.stable hy.2] at k
  change _ ≤ 4 * (μ.real (T ∩ W.atPoint x) / μ.real T)
  linarith only [hi,lo,k]

end CutOverlaps.Grid
