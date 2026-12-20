import WeightedSpectrum.FourMultiples

/-! Both limits and strict nonattainment of the score infimum in the
same explicit four-letter system. -/

noncomputable section
namespace WeightedSpectrum.Four.Example
open Filter
open scoped Topology
open Affine (gridEntropy streamLaw)

theorem different_factors : model.factor Letter.high ≠ model.factor Letter.low := by
  norm_num [System.factor,model,System.b]

theorem all_multiples {n k : ℕ} (hn : 0 < n) (hk : 1 < k) :
    model.strong law (n*k) < model.strong law n :=
  model.strict_multiples law different_factors hn hk (below_cap hn)

theorem double_lt {n : ℕ} (hn : 0 < n) :
    model.strong law (2*n) < model.strong law n := by
  rw [Nat.mul_comm]
  exact all_multiples hn (by decide)

theorem infimum_lt {n : ℕ} (hn : 0 < n) :
    sInf (model.strong law '' Set.Ioi 0) < model.strong law n := by
  have hb : BddBelow (model.strong law '' Set.Ioi 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,hm,rfl⟩
    exact model.strong_nonneg law hm
  refine lt_of_le_of_lt (csInf_le hb ?_) (double_lt hn)
  exact ⟨2*n, show 0 < 2*n from by omega, rfl⟩

theorem two_limits_strict :
    ∃ D B : ℝ,
      Tendsto (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
        atTop (𝓝 D) ∧
      Tendsto (model.strong law) atTop (𝓝 B) ∧
      B = sInf (model.strong law '' Set.Ioi 0) ∧
      D ≤ 7/8 ∧ 7/8 + 1/2^24 < B ∧ D + 1/2^24 < B ∧
      ∀ n : ℕ, 0 < n → B < model.strong law n ∧ model.strong law n < 1 ∧
        ∀ k : ℕ, 1 < k → model.strong law (n*k) < model.strong law n := by
  obtain ⟨D,B,hD,hB,he,hu,hb,hg⟩ := two_limits
  refine ⟨D,B,hD,hB,he,hu,hb,hg,fun _ hn => ?_⟩
  exact ⟨he.trans_lt (infimum_lt hn),below_cap hn,fun _ hk => all_multiples hn hk⟩

end WeightedSpectrum.Four.Example
