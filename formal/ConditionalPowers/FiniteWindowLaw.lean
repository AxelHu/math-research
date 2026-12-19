import ConditionalPowers.LawWindows

/-! An entropy increment with one bounded choice of block length for a
finite mixture. The word alphabet and its weights may change at each
use of the lemma. -/
noncomputable section
namespace ConditionalPowers.LawWindows
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
  {W : Type*} [Fintype W]

theorem finite_law (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (f : W → K) :
    ∃ ν : ProbabilityMeasure K, ∀ U : Set K, IsOpen U →
      (ν : Measure K).real U = ∑ w, U.indicator (fun _ => p w) (f w) := by
  classical
  let μ : Measure K := ∑ w, ENNReal.ofReal (p w) • Measure.dirac (f w)
  have he (s : Set K) (hm : MeasurableSet s) :
      μ s = ENNReal.ofReal (∑ w, s.indicator (fun _ => p w) (f w)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ =>
      indicator_nonneg (s:=s) (fun _ _ => hp w) _)]
    unfold μ
    rw [Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [Measure.smul_apply,Measure.dirac_apply' _ hm]
    by_cases hw : f w ∈ s <;> simp [hw]
  haveI : IsProbabilityMeasure μ := ⟨by simpa [hs] using he univ MeasurableSet.univ⟩
  refine ⟨⟨μ,inferInstance⟩,fun U hU => ?_⟩
  change (μ U).toReal = _
  rw [he _ hU.measurableSet,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun w _ => indicator_nonneg (fun _ _ => hp w) _

omit [MetricSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem lower_mean (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (f : W → K) (U : Set K) {c a : ℝ} (ha : 0 ≤ a)
    (G : W → ℝ) (hg : ∀ w, 0 ≤ G w) (hu' : ∀ w, f w ∈ U → a ≤ G w)
    (hm : c ≤ ∑ w, U.indicator (fun _ => p w) (f w)) :
    c*a ≤ ∑ w, p w * G w := by
  classical
  refine (mul_le_mul_of_nonneg_right hm ha).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ => by
    by_cases hw : f w ∈ U
    · rw [indicator_of_mem hw]
      exact mul_le_mul_of_nonneg_left (hu' w hw) (hp w)
    · rw [indicator_of_notMem hw,zero_mul]
      exact mul_nonneg (hp w) (hg w)

end ConditionalPowers.LawWindows
