import LocalPollard.ArcRealFull

/-! Two sequences of actual tests forcing the leading losses. The upper
bounds for arbitrary periodic targets are separate from this construction. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open PeriodicScore

/-- The reciprocal meshes 1/n have a fixed input mass and threshold,
with no adjustment in either prescribed mass. -/
theorem fixed_sequence :
    ∃ P T : ℕ → ℝ → ℝ,
      (∀ n : ℕ, 0 < n →
        Band (P n) ∧ Profile (T n) ∧ Function.Periodic (T n) (1/((n : ℝ)+3/8)) ∧
        mass (P n) = 5/8 ∧ Tested (T n) (1/(n : ℝ)) (1/4)) ∧
      Tendsto (fun n : ℕ =>
        (sharpCost (5/8) (5/8) (1/4) - triple (P n) (P n) (T n))/(1/(n : ℝ)))
        atTop (𝓝 (1/16)) := by
  refine ⟨fixedInput,fixedTest,?_,fixedSeq_limit.congr' ?_⟩
  · intro n hn
    obtain ⟨hp,ht,hr,hm,hw,_⟩ := fixed_witness hn
    rw [shortPeriod_reciprocal (by norm_num) (mesh_mem le_rfl hn).1
      (reciprocal_scale hn)] at hr
    simp only [mesh, add_zero] at hw
    exact ⟨hp,ht,hr,hm,hw⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨_,_,_,hm,_,_⟩ := fixed_witness hn
    simp only [fixedSeq,ratio,hm,mesh,add_zero]

/-- At any fixed phase θ, the period equals the sliding window.
The threshold is independent of n; the two input functions agree. -/
theorem exact_sequence {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ (a : ℝ) (P T : ℕ → ℝ → ℝ), a ∈ Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 0 < n →
        Band (P n) ∧ Profile (T n) ∧ Function.Periodic (T n) (1/((n : ℝ)+θ)) ∧
        Tested (T n) (1/((n : ℝ)+θ)) a) ∧
      Tendsto (fun n : ℕ =>
        (sharpCost (mass (P n)) (mass (P n)) a - triple (P n) (P n) (T n))/(1/((n : ℝ)+θ)))
        atTop (𝓝 (periodValue θ)) := by
  refine ⟨1-2*periodPoint θ,fullInput θ,fullTest θ,?_,?_,fullSeq_limit hθ⟩
  · exact (full_witness hθ (n := 1) zero_lt_one).2.2.2.1
  · intro n hn
    obtain ⟨hp,ht,hr,_,hw,_,_⟩ := full_witness hθ hn
    exact ⟨hp,ht,hr,hw⟩

/-- The maximal full-period coefficient with explicit radical constants. -/
theorem peak_sequence :
    let θ : ℝ := (27-3*Real.sqrt 17)/32
    ∃ (a : ℝ) (P T : ℕ → ℝ → ℝ), a ∈ Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 0 < n →
        Band (P n) ∧ Profile (T n) ∧ Function.Periodic (T n) (1/((n : ℝ)+θ)) ∧
        Tested (T n) (1/((n : ℝ)+θ)) a) ∧
      Tendsto (fun n : ℕ =>
        (sharpCost (mass (P n)) (mass (P n)) a - triple (P n) (P n) (T n))/(1/((n : ℝ)+θ)))
        atTop (𝓝 ((51*Real.sqrt 17-107)/1024)) := by
  have hs := exact_sequence periodTheta_mem
  rw [periodValue_at_peak] at hs
  exact hs

end LocalPollard.ArcReal
