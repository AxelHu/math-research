import ProductFibres.OriginalTwoScale

/-! Return to the scale R and real masses in the paper. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {μ : Measure E} [IsProbabilityMeasure μ]
  {S : Set (E →L[ℝ] Y)} {T : Set (E →L[ℝ] Z)} {u v : ℝ}

def powers (μ : Measure E) (S : Set (E →L[ℝ] Y)) (u : ℝ) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop, ∀ P ∈ S,
    ∃ ν : Measure E, ν ≤ μ ∧ 1 - ν.real univ ≤ C * R^(-a) ∧
      ∀ y, ν.real (P ⁻¹' closedBall y R⁻¹) ≤ C * R^(-u)

theorem powers.uniform (h : powers μ S u) : Splice.uniform μ S u := by
  obtain ⟨C,a,hC,ha,h⟩ := h
  refine ⟨C,a,hC,ha,?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually h,self_mem_nhdsWithin] with t ht' ht
  change 0 < t at ht
  intro P hP
  obtain ⟨ν,hν,hq,hy⟩ := ht' P hP
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have hi (r : ℝ) : t⁻¹ ^ (-r) = t^r := by
    rw [Real.inv_rpow ht.le,Real.rpow_neg ht.le,inv_inv]
  rw [hi] at hq
  refine ⟨ν,hν,?_,?_⟩
  · rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity)]
    apply ENNReal.ofReal_le_of_le_toReal
    exact sub_le_comm.mp hq
  · intro y
    specialize hy y
    rw [inv_inv,hi] at hy
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hy)

theorem joint.at_scale (h : joint μ S T u v) :
    ∃ H C a : ℝ, 0 < H ∧ 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P ∈ S, ∀ Q ∈ T, ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ y z, ξ.real ((P ⁻¹' closedBall y R⁻¹) ∩ (Q ⁻¹' closedBall z (R^(-(1/2:ℝ))))) ≤
          C*R^(-((u+v)/2)) := by
  obtain ⟨H,C,a,hH,hC,ha,hh⟩ := h
  refine ⟨H,C,a/2,hH,hC,by positivity,?_⟩
  have ht : Tendsto (fun R : ℝ => R^(-(1/2:ℝ))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_rpow_neg_atTop (by norm_num),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact Real.rpow_pos_of_pos hR _
  filter_upwards [ht.eventually hh,eventually_gt_atTop (0:ℝ)] with R he hR
  intro P hP Q hQ
  obtain ⟨ξ,hξ,hl,hu⟩ := he P hP Q hQ
  haveI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξ
  have hp (r : ℝ) : (R^(-(1/2:ℝ)))^r = R^(-(r/2)) := by
    rw [← Real.rpow_mul hR.le]
    congr 1
    ring
  have h2 : (R^(-(1/2:ℝ)))^2 = R⁻¹ := by
    rw [← Real.rpow_mul_natCast hR.le,show -(1/2:ℝ) * ↑(2:ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [hp,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hl
  refine ⟨ξ,hξ,sub_le_comm.mp hl,?_⟩
  intro y z
  specialize hu y z
  rw [h2,hp] at hu
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hu

end ProductFibres.Splice
