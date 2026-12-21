import LocalPollard.PeriodicScoreFixed

/-! Exact best lower and upper linear coefficients of the fixed-triple algebraic gap. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

open Filter
open scoped Topology

def normalizedGap (h : ℝ) : ℝ :=
  (arcCost (5/8) (5/8) (1/4) - fixedCost h) / h

def ratioExtension (h : ℝ) : ℝ :=
  (1/16+3*h/256-9*h^2/8192-9*h^3/4096)/(1+3*h/8)^2

theorem normalizedGap_eq {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    normalizedGap h = ratioExtension h := by
  rw [normalizedGap, fixed_gap ⟨hh.1.le,hh.2⟩, div_right_comm, ratioExtension]
  congr 1
  apply (div_eq_iff hh.1.ne').mpr
  unfold fixedQuartic
  ring

private theorem eventually_small :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with h h₀ h₁
  exact ⟨h₀, le_of_lt h₁⟩

theorem fixed_limit : Tendsto normalizedGap (𝓝[>] 0) (𝓝 (1/16)) := by
  have hc : ContinuousAt ratioExtension 0 := by
    unfold ratioExtension
    fun_prop (disch := norm_num)
  have ht : Tendsto ratioExtension (𝓝[>] 0) (𝓝 (ratioExtension 0)) :=
    hc.continuousWithinAt
  rw [show ratioExtension 0 = 1/16 by norm_num [ratioExtension]] at ht
  exact ht.congr' (eventually_small.mono fun _ h => (normalizedGap_eq h).symm)

theorem fixed_isLeast :
    IsLeast (normalizedGap '' Ioc (0 : ℝ) 1) (581/15488) := by
  refine ⟨⟨1, ⟨zero_lt_one,le_rfl⟩, ?_⟩, ?_⟩
  · rw [normalizedGap, fixed_gap_at_one, div_one]
  · rintro _ ⟨h,hh,rfl⟩
    exact (le_div_iff₀ hh.1).mpr (fixed_gap_bounds ⟨hh.1.le,hh.2⟩).1

theorem fixed_isLUB :
    IsLUB (normalizedGap '' Ioc (0 : ℝ) 1) (1/16) := by
  constructor
  · rintro _ ⟨h,hh,rfl⟩
    apply (div_le_iff₀ hh.1).mpr
    linarith only [(fixed_gap_bounds ⟨hh.1.le,hh.2⟩).2]
  · intro b hb
    exact le_of_tendsto fixed_limit
      (eventually_small.mono fun h hh => hb (mem_image_of_mem normalizedGap hh))

end LocalPollard.PeriodicScore
