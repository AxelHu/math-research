import RealMultipliers.Basin

/-! Koenigs' coordinate as the sum of the increments of normalized iterates. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers

def increment (f : ℂ → ℂ) (p : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (f (f^[n] z) - p - deriv f p * (f^[n] z - p)) / deriv f p ^ (n + 1)

def koenigs (f : ℂ → ℂ) (p : ℂ) (z : ℂ) : ℂ :=
  z - p + ∑' n, increment f p n z

namespace Attracting
variable {Ω : Set ℂ} {f : ℂ → ℂ} {p : ℂ} (A : Attracting Ω f p)
include A

theorem increment_hol (n : ℕ) : DifferentiableOn ℂ (increment f p n) Ω := by
  have hf := A.hol.differentiableOn.comp (A.iterate_hol n).differentiableOn
    (A.self.iterate n)
  exact ((hf.sub_const p).sub
    (((A.iterate_hol n).differentiableOn.sub_const p).const_mul (deriv f p))).div_const _

theorem increment_flat (n : ℕ) : deriv (increment f p n) p = 0 := by
  have hi := (A.iterate_hol n p A.mem).differentiableAt.hasDerivAt
  have hf := ((A.hol p A.mem).differentiableAt.hasDerivAt.comp_of_eq p hi
    ((show IsFixedPt f p from A.fixed).iterate n).symm)
  have he := ((hf.sub_const p).sub ((hi.sub_const p).const_mul (deriv f p))).div_const
    (deriv f p ^ (n+1))
  exact he.deriv.trans (by simp)

theorem estimate_series :
    ∃ (r : ℝ) (u : ℕ → ℝ), 0 < r ∧ ball p r ⊆ Ω ∧ Summable u ∧
      ∀ n, ∀ z ∈ ball p r, ‖increment f p n z‖ ≤ u n := by
  obtain ⟨r, b, M, hr, hb, hM, hb1, hb2, hΩ, he⟩ := A.local_estimates
  have ha := norm_pos_iff.mpr A.ne
  refine ⟨r, fun n => M * r ^ 2 / ‖deriv f p‖ * (b ^ 2 / ‖deriv f p‖) ^ n,
    hr, hΩ, (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one ha).mpr hb2)).mul_left _, ?_⟩
  intro n z hz
  obtain ⟨horb, hbound⟩ := iterate_bound hb hb1 (fun y hy => (he y hy).1) hz n
  have ht : dist (f^[n] z) p ≤ b ^ n * r :=
    hbound.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity))
  unfold increment
  rw [norm_div, norm_pow]
  calc
    _ ≤ M * (b ^ n * r) ^ 2 / ‖deriv f p‖ ^ (n+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (he _ horb).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ht 2) hM.le)
    _ = _ := by
      dsimp only
      rw [pow_succ ‖deriv f p‖ n, div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
      field_simp

omit A in
theorem increment_shift (n m : ℕ) (z : ℂ) :
    increment f p (n+m) z = increment f p n (f^[m] z) / deriv f p ^ m := by
  unfold increment
  rw [iterate_add_apply, ← div_mul_eq_div_div, show n+m+1 = n+1+m by omega, pow_add]

theorem summable {z : ℂ} (hz : z ∈ Ω) : Summable (fun n => increment f p n z) := by
  obtain ⟨r, u, hr, _, hu, he⟩ := A.estimate_series
  obtain ⟨m, hm⟩ := ((A.converges hz).eventually (ball_mem_nhds p hr)).exists
  apply (summable_nat_add_iff m).mp
  have hs : Summable (fun n => increment f p n (f^[m] z)) :=
    Summable.of_norm_bounded hu (fun n => he _ _ hm)
  simpa only [increment_shift] using hs.div_const (deriv f p ^ m)

theorem intertwines {z : ℂ} (hz : z ∈ Ω) :
    koenigs f p (f z) = deriv f p * koenigs f p z := by
  have hne := A.ne
  have he : ∀ n, increment f p n (f z) = deriv f p * increment f p (n+1) z := by
    intro n
    rw [increment_shift (f := f) (p := p) n 1 z, pow_one, iterate_one]
    field_simp
  unfold koenigs
  rw [(A.summable hz).tsum_eq_zero_add, tsum_congr he, tsum_mul_left]
  simp only [increment, iterate_zero_apply, zero_add, pow_one]
  field_simp
  ring

theorem value : koenigs f p p = 0 := by
  have he : ∀ n, increment f p n p = 0 := by
    intro n
    have hi : f^[n] p = p := (show IsFixedPt f p from A.fixed).iterate n
    simp [increment, hi, A.fixed]
  simp [koenigs, he]

theorem iterate_intertwines {z : ℂ} (hz : z ∈ Ω) (n : ℕ) :
    koenigs f p (f^[n] z) = deriv f p ^ n * koenigs f p z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', A.intertwines (A.self.iterate _ hz), ih, pow_succ', mul_assoc]

end Attracting
end RealMultipliers
