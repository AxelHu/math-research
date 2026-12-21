import OuterEntropy.UpperMinimum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Normed.Group.Tannery

/-! A simultaneous thinning functional for a countable family of
information fields. The fields need not be comparable. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OuterEntropy.Pruning

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → MeasurableSpace Ω} {t : ι → ℝ} {A : Set Ω}

/-- The deleted part visible to each of the observers, before union. -/
abbrev Cuts (D : ι → MeasurableSpace Ω) :=
  {B : ι → Set Ω // ∀ i, MeasurableSet[D i] (B i)}

def keep (A : Set Ω) (B : Cuts D) : Set Ω := A \ ⋃ i, B.val i

def potential (μ : Measure Ω) (t : ι → ℝ) (A : Set Ω) (B : Cuts D) : ℝ :=
  μ.real (keep A B) + ∑' i, t i * μ.real (B.val i)

lemma cost_summable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (B : Cuts D) :
    Summable (fun i => t i * μ.real (B.val i)) :=
  hs.of_nonneg_of_le (fun i => mul_nonneg (ht i) measureReal_nonneg)
    (fun i => mul_le_of_le_one_right (ht i) measureReal_le_one)

omit [IsProbabilityMeasure μ] in
lemma potential_nonneg (ht : ∀ i, 0 ≤ t i) (B : Cuts D) :
    0 ≤ potential μ t A B :=
  add_nonneg measureReal_nonneg (tsum_nonneg fun i => mul_nonneg (ht i) measureReal_nonneg)

lemma keep_antitone (A : Set Ω) : Antitone (keep (D := D) A) := by
  intro B C h
  exact diff_subset_diff_right (iUnion_mono fun i => h i)

lemma keep_measurable [Countable ι] (hA : MeasurableSet A)
    (sub : ∀ i, D i ≤ m) (B : Cuts D) : MeasurableSet (keep A B) :=
  hA.diff (MeasurableSet.iUnion fun i => sub i _ (B.property i))

lemma increasing_cost_limit [Countable ι] (hA : MeasurableSet A)
    (sub : ∀ i, D i ≤ m) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (x : ℕ → Cuts D) (hx : Monotone x) :
    ∃ y, (∀ n, x n ≤ y) ∧
      Tendsto (fun n => potential μ t A (x n)) atTop (𝓝 (potential μ t A y)) := by
  let y : Cuts D := ⟨fun i => ⋃ n, (x n).val i,
    fun i => MeasurableSet.iUnion fun n => (x n).property i⟩
  have hy (n : ℕ) : x n ≤ y := by
    intro i
    exact subset_iUnion (fun l => (x l).val i) n
  have hk : keep A y = ⋂ n, keep A (x n) := by
    apply Subset.antisymm
    · exact subset_iInter fun n => keep_antitone A (hy n)
    · intro z hz
      refine ⟨(mem_iInter.mp hz 0).1, ?_⟩
      rintro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨n, hn⟩ := mem_iUnion.mp hi
      exact (mem_iInter.mp hz n).2 (mem_iUnion.mpr ⟨i,hn⟩)
  have ha : Tendsto (fun n => μ.real (keep A (x n))) atTop (𝓝 (μ.real (keep A y))) := by
    rw [hk]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ)
        (fun n => (keep_measurable hA sub (x n)).nullMeasurableSet)
        ((keep_antitone A).comp_monotone hx) ⟨0, measure_ne_top μ _⟩)
  have hb (i : ι) :
      Tendsto (fun n => μ.real ((x n).val i)) atTop (𝓝 (μ.real (y.val i))) := by
    have hm : Monotone fun n => (x n).val i := fun _ _ h => hx h i
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hm)
  refine ⟨y,hy,ha.add ?_⟩
  apply tendsto_tsum_of_dominated_convergence hs (fun i => (hb i).const_mul (t i))
  refine Eventually.of_forall fun n i => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (ht i) measureReal_nonneg)]
  exact mul_le_of_le_one_right (ht i) measureReal_le_one

end OuterEntropy.Pruning
