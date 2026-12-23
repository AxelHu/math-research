import CutOverlaps.SevenDimension

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

open History.Sim Variation

/-- Even restrictions to the attractor distinguish all finite spellings,
including words of different lengths and the empty word. -/
theorem distinguish {u v : List Letters}
    (e : EqOn (RealMultipliers.word f u) (RealMultipliers.word f v) carpet) : u = v := by
  apply large_free.semigroup full
  apply (large_core.detects (read_mem full u) (read_mem full v)).mp
  exact ((read_word full u).mono inside).trans (e.trans ((read_word full v).mono inside).symm)

/-- Example 1.2.4. The horizontal interval times the middle-thirds Cantor
set is unchanged, although the distinct-map pressure zero increases.
The last assertion quantifies over every stationary input on seven letters. -/
theorem seven :
    OpenFamily disc f ∧ OpenFamily disc six ∧
    attractor f 0 = carpet ∧ attractor six 0 = carpet ∧
    MapsTo (f none) carpet carpet ∧
    (∀ u v, EqOn (RealMultipliers.word f u) (RealMultipliers.word f v) carpet → u = v) ∧
    (∀ n, (level full n).card = 7 ^ n) ∧
    (∀ s : ℝ, 0 ≤ s ∧ pressure carpet full s = 0 ↔ s = value 7) ∧
    (∀ s : ℝ, 0 ≤ s ∧ pressure carpet grid s = 0 ↔ s = value 6) ∧
    Result carpet (value 6) ∧ value 6 = 1 + Real.log 2 / Real.log 3 ∧ value 6 < value 7 ∧
    (∀ [MeasurableSpace Letters] [MeasurableSingletonClass Letters] (p : Law Letters),
      p.rate (onQuotient ratio (move id) horizontal) ≤ 1 ∧
      p.score ratio (move id) horizontal ≤ value 6) := by
  refine ⟨full,grid,(large_core.unique in_disc).symm,(small_core.unique in_disc).symm,
    into none,fun _ _ => distinguish,?_,?_,?_,exact_dimension,split,gap,?_⟩
  · intro n
    rw [count full large_free,total_count]
  · intro s
    have data := And.intro (log_nonneg 7 (by decide)) large_zero
    exact ⟨fun h => large_core.root.unique h data,by rintro rfl; exact data⟩
  · intro s
    have data := And.intro (log_nonneg 6 (by decide)) small_zero
    exact ⟨fun h => small_core.root.unique h data,by rintro rfl; exact data⟩
  intro _ _ p
  exact ⟨(two id p).trans_eq (div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'),
    obstruction p⟩

end CutOverlaps.Seven
