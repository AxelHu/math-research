module

public import OrderedGluing.PowerSum

@[expose] public section

/-!
# The universal constant forced by one uniform cyclic input

Take z tending to one on the circle. Comparing the lower variance
estimate with any exponential upper bound forces the coefficient
to be at most (n²-1)/(24 n²).
-/

noncomputable section
open Filter
open scoped Topology
namespace OrderedPhases.Power.Residues

private theorem barrier {n : ℕ} {z : Circle} {c : ℝ}
    (hz : 0 < chord z ^ 2)
    (h : ‖geometric n z‖ ≤ n * Real.exp (-c * chord (z^n)^2)) :
    2*c*‖geometric n z‖^4 ≤ (n:ℝ)^2 * ((n:ℝ)^2-1)/12 := by
  let y := c * (‖geometric n z‖ * chord z)^2
  rw [chord_power, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)] at h
  have h' := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) h 2
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add] at h'
  have ht := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y+y))
    (sq_nonneg ‖geometric n z‖)).trans h'
  dsimp [y] at ht
  apply le_of_mul_le_mul_right _ hz
  linear_combination ht + geometric_lower n z

private theorem chord_near {t : ℝ} (h : 0 < t) (h' : t < Real.pi) :
    0 < chord (Circle.exp t)^2 := by
  apply sq_pos_of_ne_zero
  rw [chord, norm_ne_zero_iff]
  intro he
  have hi := congrArg Complex.im (sub_eq_zero.mp he)
  simp [Circle.coe_exp, Complex.exp_im] at hi
  exact (Real.sin_pos_of_pos_of_lt_pi h h').ne' hi

theorem geometric_barrier {n : ℕ} [NeZero n] {c : ℝ}
    (h : ∀ z : Circle, ‖geometric n z‖ ≤ n * Real.exp (-c * chord (z^n)^2)) :
    c ≤ constant n := by
  let r := fun t : ℝ => ‖geometric n (Circle.exp t)‖
  have hc : Continuous r := by
    apply Continuous.norm
    exact continuous_finsetSum _ fun i _ =>
      (continuous_subtypeVal.comp Circle.exp.continuous).pow i
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (n:ℝ)) := by
    have hh := tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
    simpa [r, geometric] using hh
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds Real.pi_pos)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2*c*(r t)^4 ≤ (n:ℝ)^2*((n:ℝ)^2-1)/12 := by
    filter_upwards [ht, hp] with t ht' hp'
    exact barrier (chord_near ht' hp') (h _)
  have hl : Tendsto (fun t => 2*c*(r t)^4) (𝓝[>] (0 : ℝ)) (𝓝 (2*c*(n:ℝ)^4)) :=
    tendsto_const_nhds.mul (hr.pow 4)
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [constant, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  linarith only [le_of_tendsto hl hall]

end OrderedPhases.Power.Residues
