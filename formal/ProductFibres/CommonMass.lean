import ProductFibres.ScaleRadius
import Mathlib.MeasureTheory.Measure.SubFinite

/-! A common restriction for finitely many observations, retaining the sum
of the individual loss bounds as an upper bound for the total loss. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {I E : Type*} [Fintype I] [MeasurableSpace E] {μ : Measure E}
  [IsProbabilityMeasure μ]

theorem common_mass (ν : I → Measure E) (hν : ∀ i, ν i ≤ μ)
    (loss : I → ℝ≥0∞) (hloss : ∀ i, 1 - loss i ≤ ν i univ) :
    ∃ α : Measure E, α ≤ μ ∧ 1 - ∑ i, loss i ≤ α univ ∧ ∀ i, α ≤ ν i := by
  haveI : ∀ i, IsFiniteMeasure (ν i) := fun i => isFiniteMeasure_of_le μ (hν i)
  let δ : Measure E := ∑ i, (μ - ν i)
  refine ⟨μ - δ,Measure.sub_le,?_,?_⟩
  · have h : μ ≤ μ - δ + δ := Measure.sub_le_iff_le_add.mp le_rfl
    have h' := h univ
    rw [measure_univ,Measure.add_apply] at h'
    apply tsub_le_iff_right.mpr
    refine h'.trans (add_le_add le_rfl ?_)
    unfold δ
    rw [Measure.finset_sum_apply]
    apply Finset.sum_le_sum
    intro i _
    rw [Measure.sub_apply MeasurableSet.univ (hν i),measure_univ]
    exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp (hloss i))
  · intro i
    have h : μ - ν i ≤ δ :=
      Finset.single_le_sum (f:=fun j => μ - ν j)
        (fun j _ => bot_le) (Finset.mem_univ i)
    apply Measure.sub_le_of_le_add
    rw [add_comm]
    exact (Measure.sub_add_cancel_of_le (hν i)).symm.le.trans (add_le_add h le_rfl)

variable [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

theorem simultaneous {S : ∀ i, Set (E →L[ℝ] Y i)} {u : I → ℝ}
    (hc : ∀ i, Splice.uniform μ (S i) (u i)) {D : ℝ} (hD : 0 < D) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
        ∃ α : Measure E, α ≤ μ ∧ 1 - ENNReal.ofReal (B*t^b) ≤ α univ ∧
          ∀ i y, α (P i ⁻¹' closedBall y (D*t)) ≤ ENNReal.ofReal (B*t^(u i)) := by
  choose A a hA ha good using fun i => Splice.enlarge (hc i) hD
  let B := ∑ i, A i
  let b := Finset.univ.inf' Finset.univ_nonempty a
  have hb : 0 < b := (Finset.lt_inf'_iff _).mpr fun i _ => ha i
  have hB : 0 < B := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  refine ⟨B,b,hB,hb,?_⟩
  filter_upwards [eventually_all.mpr good,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with t h ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  intro P hP
  choose ν hν hloss hcap using fun i => h i (P i) (hP i)
  obtain ⟨α,hα,hm,hle⟩ := common_mass ν hν (fun i => ENNReal.ofReal (A i*t^(a i))) hloss
  refine ⟨α,hα,(tsub_le_tsub_left ?_ _).trans hm,?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hA i).le
      (Real.rpow_nonneg ht.le _))]
    apply ENNReal.ofReal_le_ofReal
    unfold B
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht'.le (Finset.inf'_le a hi)) (hA i).le
  · intro i y
    exact (hle i _).trans ((hcap i y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ i))
        (Real.rpow_nonneg ht.le _))))

end ProductFibres.Layers
