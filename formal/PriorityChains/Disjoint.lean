import PriorityChains.Model
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! A probability measure on the labels gives the baseline n for all positive heights. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {h m : ι → ℝ}

def points (m : ι → ℝ) : Measure ι :=
  Measure.sum (fun i => ENNReal.ofReal (m i) • Measure.dirac i)

omit [MeasurableSingletonClass ι] in
theorem points_probability (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1) :
    IsProbabilityMeasure (points m) := by
  constructor
  simp only [points,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hm i),hs,ENNReal.ofReal_one]

theorem points_singleton (hm : ∀ i, 0 ≤ m i) (j : ι) :
    (points m).real {j} = m j := by
  classical
  rw [Measure.real,points,Measure.sum_apply _ (measurableSet_singleton j),
    tsum_fintype,sum_eq_single j]
  · simp [Measure.smul_apply,ENNReal.toReal_ofReal (hm j)]
  · intro i _ hi
    simp [Measure.smul_apply,Set.indicator,hi]
  · simp

theorem disjoint_cost (μ : Measure ι) [IsFiniteMeasure μ] (hh : ∀ i, 0 < h i) :
    sSup (costs μ 2 h (fun i => {i})) = ∑ i, h i * (μ.real {i})^2 := by
  let T : ι → Set ι := fun i => {i}
  have hT : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr hij
  have ht : spend μ 2 h T ∈ costs μ 2 h T :=
    ⟨T,fun i => measurableSet_singleton i,fun _ => Set.Subset.rfl,hT,rfl⟩
  have hsup : sSup (costs μ 2 h T) = spend μ 2 h T := by
    refine le_antisymm (csSup_le ⟨_,ht⟩ ?_)
      (le_csSup (costs_bounded μ T hh (by norm_num : (0:ℝ) < 2)) ht)
    rintro _ ⟨E,_,he,_,rfl⟩
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (he i)) (by norm_num))
      (Real.rpow_nonneg (hh i).le _)
  rw [hsup]
  norm_num [spend,T,Real.rpow_two]

theorem disjoint_root (μ : Measure ι) [IsFiniteMeasure μ] (h : ι → ℝ) :
    numeratorRoot μ (fun i => {i}) h = ∑ i, μ.real {i} * Real.sqrt (h i) := by
  classical
  unfold numeratorRoot
  rw [integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Set.indicator,Ne.symm hi]
  · simp

theorem baseline [Nonempty ι] (hh : ∀ i, 0 < h i) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧
      0 < sSup (costs μ 2 h (fun i => {i})) ∧
      (numeratorRoot μ (fun i => {i}) h)^2 / sSup (costs μ 2 h (fun i => {i})) =
        (Fintype.card ι : ℝ) := by
  let d := ∑ i, 1 / Real.sqrt (h i)
  let p := 1 / d
  let u := fun i => p * (1 / Real.sqrt (h i))
  have hr (i) := Real.sqrt_pos.mpr (hh i)
  have hd : 0 < d := sum_pos (fun i _ => one_div_pos.mpr (hr i)) univ_nonempty
  have hp : 0 < p := one_div_pos.mpr hd
  have hu (i) : 0 ≤ u i := (mul_pos hp (one_div_pos.mpr (hr i))).le
  have hs : ∑ i, u i = 1 := by
    rw [show ∑ i, u i = p*d from (mul_sum ..).symm]
    exact one_div_mul_cancel hd.ne'
  haveI : IsProbabilityMeasure (points u) := points_probability hu hs
  refine ⟨points u,inferInstance,?_⟩
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha (i) : (points u).real {i} * Real.sqrt (h i) = p := by
    rw [points_singleton hu]
    dsimp only [u]
    rw [mul_assoc,one_div_mul_cancel (hr i).ne',mul_one]
  have hb (i) : h i * ((points u).real {i})^2 = p^2 := by
    calc
      _ = ((points u).real {i} * Real.sqrt (h i))^2 := by
        rw [mul_pow,Real.sq_sqrt (hh i).le,mul_comm]
      _ = _ := by rw [ha]
  rw [disjoint_cost _ hh,disjoint_root]
  simp only [ha,hb,sum_const,card_univ,nsmul_eq_mul]
  exact ⟨by positivity,by field_simp⟩

end PriorityChains
