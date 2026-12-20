import VerticalPrediction.Digits
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Uniform finite covers of finer binary grids

If at every sufficiently fine resolution the same bounded number of
cells loses at most a fixed mass, then the nonatomic mass is no larger.
-/

namespace VerticalPrediction

open MeasureTheory Filter
open scoped Topology
noncomputable section

def block (n : ℕ) (i : ℤ) := {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ cell n x = i}

lemma block_measurable (n : ℕ) (i : ℤ) : MeasurableSet (block n i) :=
  measurableSet_Ico.inter (measurableSet_eq_fun (cell_measurable n) measurable_const)

lemma blocks_decrease (x : ℝ) : Antitone (fun n => block n (cell n x)) := by
  refine antitone_nat_of_succ_le fun n y h => ?_
  exact ⟨h.1, cell_mono h.2⟩

lemma blocks_shrink (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    (⋂ n, block n (cell n x)) ⊆ {x} := by
  intro y hy
  have hh := Set.mem_iInter.mp hy
  have ht : Tendsto (fun n : ℕ => 1 / (2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  have hle : |Int.fract y - Int.fract x| ≤ 0 :=
    ge_of_tendsto ht (Eventually.of_forall fun n => cell_close (hh n).2)
  rw [Int.fract_eq_self.mpr (hh 0).1, Int.fract_eq_self.mpr hx] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def light (μ : Measure ℝ) (δ : ℝ) (n : ℕ) :=
  {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ μ.real (block n (cell n x)) < δ}

lemma light_mono (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) : Monotone (light μ δ) := by
  intro n m h x hx
  exact ⟨hx.1,lt_of_le_of_lt (measureReal_mono (blocks_decrease x h)) hx.2⟩

lemma light_union {δ : ℝ} (hd : 0 < δ) :
    {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ μ {x} = 0} ⊆ ⋃ n, light μ δ n := by
  intro x hx
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (block_measurable n (cell n x)).nullMeasurableSet)
    (blocks_decrease x) ⟨0,measure_ne_top _ _⟩
  rw [measure_mono_null (blocks_shrink x hx.1) hx.2] at ht
  have hr := (ENNReal.tendsto_toReal (by simp)).comp ht
  rw [ENNReal.toReal_zero] at hr
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hd)).exists
  exact Set.mem_iUnion.mpr ⟨n,hx.1,hn⟩

lemma light_bound {n : ℕ} {δ : ℝ} (hd : 0 < δ) (s : Finset ℤ) :
    μ.real (light μ δ n) ≤ μ.real {x | cell n x ∉ s} + s.card * δ := by
  classical
  let t := s.filter (fun i => μ.real (block n i) < δ)
  have hs : light μ δ n ⊆ {x | cell n x ∉ s} ∪ ⋃ i ∈ t, block n i := by
    intro x hx
    by_cases h : cell n x ∈ s
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨h,hx.2⟩) ⟨hx.1,rfl⟩)
    · exact Or.inl h
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_right ((measureReal_biUnion_finset_le _ _).trans ?_) _))
  calc
    _ ≤ ∑ _i ∈ t, δ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ = (t.card : ℝ) * δ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le s (fun i => μ.real (block n i) < δ)) hd.le

def diffuse (μ : Measure ℝ) := {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ μ {x} = 0}

theorem finite_cover {D : ℝ} {N : ℕ}
    (h : ∀ᶠ n in atTop, ∃ s : Finset ℤ, s.card ≤ N ∧ μ.real {x | cell n x ∉ s} ≤ D) :
    μ.real (diffuse μ) ≤ D := by
  by_contra! hh
  let δ := (μ.real (diffuse μ) - D) / (N+1:ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (light_mono μ δ)
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  have hle : μ.real (⋃ n, light μ δ n) ≤ D + N * δ := by
    refine le_of_tendsto hr ?_
    filter_upwards [h] with n hn
    obtain ⟨s,hs,he⟩ := hn
    exact (light_bound hd s).trans
      (add_le_add he (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd.le))
  have ha : μ.real (diffuse μ) ≤ D + N * δ :=
    (measureReal_mono (light_union hd)).trans hle
  have hb : δ * (N+1:ℝ) = μ.real (diffuse μ) - D := div_mul_cancel₀ _ (by positivity)
  linarith

theorem countable_support (h : MeasurePreserving (shift 1) μ μ)
    (hd : μ.real (diffuse μ) = 0) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 := by
  let S := {x : ℝ | 0 < μ {x}}
  have hs : S.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x : ℝ => measurableSet_singleton x) (fun _ _ hne => Set.disjoint_singleton.mpr hne)
  refine ⟨S,hs,?_⟩
  have hc : μ (Set.Ico (0:ℝ) 1)ᶜ = 0 := by
    rw [← h.measure_preimage measurableSet_Ico.compl.nullMeasurableSet]
    exact measure_mono_null (t := ∅) (fun x hx => hx (shift_bounds 1 x)) measure_empty
  refine measure_mono_null (t := diffuse μ ∪ (Set.Ico (0:ℝ) 1)ᶜ) ?_
    (measure_union_null ((measureReal_eq_zero_iff).mp hd) hc)
  intro x hx
  by_cases hm : x ∈ Set.Ico (0:ℝ) 1
  · exact Or.inl ⟨hm,nonpos_iff_eq_zero.mp (not_lt.mp hx)⟩
  · exact Or.inr hm

end
end VerticalPrediction
