import LocalPollard.MeshWitnessLimits

/-! Exact lower and upper limits of the explicitly constructed examples.
These equalities are asserted for the benchmark, before taking any supremum. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open ArcReal PeriodicScore

theorem real_witness {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    ∃ (P T : ℝ → ℝ) (b : ℝ), Band P ∧ Profile T ∧ b ∈ Icc (0:ℝ) 1 ∧
      Tested T h b ∧ (∀ t, Tested T h t ↔ t ≤ b) ∧ Indicators P T h ∧
      |sharpCost (mass P) (mass P) b - triple P P T - h * leading (Int.fract (1/h))|
        ≤ 3*h^2/2 := by
  obtain ⟨⟨hp,ht,hb,hw,hm,hi⟩,he⟩ := atWindow_witness hh
  refine ⟨(atWindow h).input,(atWindow h).test,(atWindow h).level,hp,ht,hb,hw,hm,hi,?_⟩
  calc
    _ = |(benchmark h - leading (Int.fract (1/h)))*h| := by
      rw [benchmark,Trial.value,ratio,sub_mul,div_mul_cancel₀ _ hh.1.ne',mul_comm h]
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos hh.1]
      exact (mul_le_mul_of_nonneg_right he hh.1.le).trans (by ring_nf; exact le_rfl)

theorem eventually_window : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hl hu
  exact ⟨hl,le_of_lt hu⟩

theorem leading_range (h : ℝ) :
    (Real.sqrt 2-1)/8 ≤ leading (Int.fract (1/h)) ∧
    leading (Int.fract (1/h)) ≤ periodPeak := by
  have hm : leading (Int.fract (1/h)) ∈ leading '' Icc (0:ℝ) 1 :=
    ⟨Int.fract (1/h),⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,rfl⟩
  exact ⟨leading_minimum.2 hm,leading_maximum.2 hm⟩

theorem benchmark_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) benchmark := by
  refine ⟨(Real.sqrt 2-1)/8 - 2,?_⟩
  apply eventually_window.mono
  intro h hh
  change (Real.sqrt 2-1)/8 - 2 ≤ benchmark h
  linarith only [hh.2,(abs_le.mp (atWindow_witness hh).2).1,(leading_range h).1]

theorem benchmark_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) benchmark := by
  refine ⟨periodPeak+2,?_⟩
  apply eventually_window.mono
  intro h hh
  change benchmark h ≤ periodPeak+2
  linarith only [hh.2,(abs_le.mp (atWindow_witness hh).2).2,(leading_range h).2]

theorem benchmark_liminf : liminf benchmark (𝓝[>] (0:ℝ)) = (Real.sqrt 2-1)/8 := by
  apply le_antisymm
  · apply liminf_le_of_le benchmark_below
    intro b hb
    have ht := benchmark_limit (η := lateCut)
      ⟨by linarith only [lateCut_bounds.1],by linarith only [lateCut_bounds.2]⟩
    rw [leading_at_minimum] at ht
    exact ge_of_tendsto ht ((mesh_limit lateCut).eventually hb)
  · have ht := atWindow_error.add_const ((Real.sqrt 2-1)/8)
    rw [zero_add] at ht
    rw [← ht.liminf_eq]
    apply liminf_le_liminf _ ht.isBoundedUnder_ge benchmark_above.isCobounded_flip
    exact Eventually.of_forall fun h => by linarith only [(leading_range h).1]

theorem benchmark_limsup : limsup benchmark (𝓝[>] (0:ℝ)) = periodPeak := by
  apply le_antisymm
  · have ht := atWindow_error.add_const periodPeak
    rw [zero_add] at ht
    rw [← ht.limsup_eq]
    apply limsup_le_limsup _ benchmark_below.isCobounded_flip ht.isBoundedUnder_le
    exact Eventually.of_forall fun h => by linarith only [(leading_range h).2]
  · apply le_limsup_of_le benchmark_above
    intro b hb
    have ht := benchmark_limit periodTheta_mem
    rw [leading_at_maximum] at ht
    exact le_of_tendsto ht ((mesh_limit periodTheta).eventually hb)

end LocalPollard.MeshWitness
