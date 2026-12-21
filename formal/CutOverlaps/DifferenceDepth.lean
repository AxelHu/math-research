import CutOverlaps.DifferencePeak

/-! The number of nodes depends on the target exponent and
the suffix fraction. All constants of interpolation may be
chosen afterwards. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Interpolate
open Components Angles Phase

variable {ρ u : ℝ}

theorem small (nn : 0 ≤ ρ) (thin : ρ < 1) (pu : 0 < u)
    {δ : ℝ} (pos : 0 < δ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D*ρ^Signal.linearLevel u n < δ := by
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one nn thin).comp (Signal.diverge pu)
  simpa only [Function.comp_apply,mul_zero] using
    (limit.const_mul D).eventually (gt_mem_nhds (show D*0 < δ by simpa using pos))

theorem depth (pr : 0 < ρ) (thin : ρ < 1) (pu : 0 < u) (R : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
      2*C*(ρ^Signal.linearLevel u n)^q ≤ period ((R+1)*n) := by
  obtain ⟨ν,pν,low⟩ := Anchor.decay_exponent pr thin
  have pos := mul_pos pν pu
  obtain ⟨q,high⟩ := exists_nat_gt (((R+1:ℕ):ℝ)/(ν*u))
  have pq : 0 < q := by
    exact_mod_cast (show (0:ℝ) < q from lt_trans (by positivity) high)
  have room := (div_lt_iff₀ pos).mp high
  refine ⟨q,pq,fun C pc => ?_⟩
  filter_upwards [Anchor.absorb room (2*C)] with n bound
  rw [period,Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg pr.le _) (pow_le_pow_left₀ pr.le low _) q)
    (show 0 ≤ 2*C by positivity)) ?_
  rw [←tolerance_power,←tolerance_power]
  refine le_trans (mul_le_mul_of_nonneg_left (tolerance_anti ?_)
    (show 0 ≤ 2*C by positivity)) bound
  have pay := mul_le_mul_of_nonneg_left (Signal.lower u n)
    (show 0 ≤ q*ν by positivity)
  linarith only [pay]

end CutOverlaps.Interpolate
