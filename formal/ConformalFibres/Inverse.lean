import ConformalFibres.Along

/-! The opposite posterior estimate uses a finite open cover with bounded
total source mass. Only the output mass of a containing set is needed,
so there is no output partition and no separation requirement. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [MetricSpace Y] [MeasurableSpace Y]
  {σ : Measure X} [IsFiniteMeasure σ] {F : X → Y}

omit [MetricSpace Y] in
theorem low_posterior_mass (hF : Measurable F)
    {E : Set X} (hE : IsOpen E) {W : Set Y} (hW : MeasurableSet W)
    (ε : ℝ≥0∞) :
    σ (F ⁻¹' (W ∩ {y | condDistrib id F σ y E * σ.map F W < ε * σ E}) ∩ E) ≤
      ε * σ E := by
  let κ := condDistrib id F σ
  let A : Set Y := W ∩ {y | κ y E * σ.map F W < ε * σ E}
  have hA : MeasurableSet A := hW.inter
    (measurableSet_lt ((Kernel.measurable_coe κ hE.measurableSet).mul measurable_const)
      measurable_const)
  change σ (F ⁻¹' A ∩ E) ≤ _
  rw [← Measure.restrict_apply (hF hA), ← Measure.map_apply hF hA,
    (condDistrib_open σ hF).restrict_map E hE,
    withDensity_apply _ hA]
  by_cases hw : σ.map F W = 0
  · rw [setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left hw)]
    exact zero_le _
  have ht := measure_ne_top (σ.map F) W
  calc
    _ ≤ ∫⁻ _ in A, ε * σ E / σ.map F W ∂σ.map F := by
      apply setLIntegral_mono' hA
      intro y hy
      exact (ENNReal.le_div_iff_mul_le (Or.inl hw) (Or.inl ht)).mpr hy.2.le
    _ ≤ ε * σ E / σ.map F W * σ.map F W := by
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono inter_subset_left) _
    _ = _ := ENNReal.div_mul_cancel hw ht

/-- Here u is an inner source radius, r an outer source radius and v an
outer output radius. The enlarged source sets may overlap. -/
structure BallCover (σ : Measure X) (F : X → Y) (u r v C : ℝ≥0∞) where
  count : ℕ
  E : Fin count → Set X
  W : Fin count → Set Y
  isOpen : ∀ i, IsOpen (E i)
  measurable : ∀ i, MeasurableSet (W i)
  total : ∑ i, σ (E i) ≤ C
  cover : ∀ x, ∃ i, closedEBall x u ⊆ E i ∧ E i ⊆ closedEBall x r ∧
    F x ∈ W i ∧ W i ⊆ closedEBall (F x) v

variable {u r v : ℕ → ℝ≥0∞} {C : ℝ≥0∞}

theorem ae_lower_mass (d : ∀ n, BallCover σ F (u n) (r n) (v n) C)
    (hF : Measurable F) (hC : C ≠ ∞) {ε : ℝ≥0∞} (hε : ε < 1) :
    ∀ᵐ x ∂σ, ∀ᶠ n : ℕ in atTop,
      ε ^ n * σ (closedEBall x (u n)) ≤
      condDistrib id F σ (F x) (closedEBall x (r n)) *
        σ.map F (closedEBall (F x) (v n)) := by
  let A (n : ℕ) (i : Fin (d n).count) := (d n).W i ∩
    {y | condDistrib id F σ y ((d n).E i) * σ.map F ((d n).W i) <
      ε ^ n * σ ((d n).E i)}
  let bad (n : ℕ) := ⋃ i, F ⁻¹' A n i ∩ (d n).E i
  have hb (n : ℕ) : σ (bad n) ≤ C * ε ^ n := by
    refine (measure_iUnion_fintype_le σ _).trans ?_
    calc
      _ ≤ ∑ i, ε ^ n * σ ((d n).E i) := Finset.sum_le_sum fun i _ =>
        low_posterior_mass hF ((d n).isOpen i) ((d n).measurable i) _
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm C]
        exact mul_le_mul_right (d n).total _
  have hsum : (∑' n, σ (bad n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hε).ne')
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  obtain ⟨i, hl, hr, hw, hv⟩ := (d n).cover x
  have h : ε ^ n * σ ((d n).E i) ≤
      condDistrib id F σ (F x) ((d n).E i) * σ.map F ((d n).W i) := by
    by_contra! h
    exact hn (mem_iUnion.mpr ⟨i, ⟨hw, h⟩, hl mem_closedEBall_self⟩)
  exact (mul_le_mul_right (measure_mono hl) _).trans
    (h.trans (mul_le_mul' (measure_mono hr) (measure_mono hv)))

end ConformalFibres
