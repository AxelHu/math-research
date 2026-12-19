import ConditionalPowers.PinSlabSeparation

/-! Detection of a unit row on at least one of a finite family of
independent coordinates. The index is allowed to depend on the row. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open Function Filter Topology Metric

variable {I : Type*} [Fintype I] [DecidableEq I] {T : I → Type*}
    [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)]

theorem key_coordinate (T : I → Type*) [∀ i, NormedAddCommGroup (T i)]
    [∀ i, NormedSpace ℝ (T i)] [∀ i, FiniteDimensional ℝ (T i)] :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ L : (∀ i,T i) →L[ℝ] ℝ, ‖L‖ = 1 →
      ∃ i, t ≤ ‖L.comp (ContinuousLinearMap.single ℝ T i)‖ := by
  obtain ⟨t,ht,hkey⟩ := uniform_threshold (isCompact_sphere (0 : (∀ i,T i) →L[ℝ] ℝ) 1)
    (fun L r => ∃ i, r ≤ ‖L.comp (ContinuousLinearMap.single ℝ T i)‖)
    (fun _ _ _ h ⟨i,hi⟩ => ⟨i,h.trans hi⟩) (by
      intro L hL
      have hl : ‖L‖ = 1 := by simpa using hL
      have hn : ∃ i, L.comp (ContinuousLinearMap.single ℝ T i) ≠ 0 := by
        by_contra! he
        have hz : L = 0 := by
          ext x
          rw [← ContinuousLinearMap.sum_comp_single (R:=ℝ) (φ:=T) (M:=ℝ) L x]
          simp only [he,ContinuousLinearMap.zero_apply,Finset.sum_const_zero]
        simp [hz] at hl
      obtain ⟨i,hi⟩ := hn
      let f := fun R : (∀ i,T i) →L[ℝ] ℝ => ‖R.comp (ContinuousLinearMap.single ℝ T i)‖
      have hf : Continuous f := (continuous_id.clm_comp continuous_const).norm
      have hp : 0 < f L := norm_pos_iff.mpr hi
      refine ⟨_, half_pos hp, ?_⟩
      filter_upwards [hf.continuousAt.eventually (le_mem_nhds (half_lt_self hp))] with R hR
      exact ⟨i,hR⟩)
  refine ⟨min t 1, lt_min ht one_pos, min_le_right .., ?_⟩
  intro L hL
  obtain ⟨i,hi⟩ := hkey L (by simpa using hL)
  exact ⟨i, (min_le_left ..).trans hi⟩

omit [Fintype I] [∀ i, FiniteDimensional ℝ (T i)] in
theorem update_row (L : (∀ i,T i) →L[ℝ] ℝ) (x : ∀ i,T i) (i : I) (y : T i) :
    L (update x i y) = L (update x i 0) + L.comp (ContinuousLinearMap.single ℝ T i) y := by
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

end ConditionalPowers.PinSlab
