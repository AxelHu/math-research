module

public import OrderedGluing.Uniform

@[expose] public section

/-!
# Sharpness of the linear coefficient

Any proposed coefficient valid even for just the uniform one-input
problem is at most one. The proof uses the elementary tangent bound
for the exponential, avoiding any asymptotic series.
-/

noncomputable section
open Filter
open scoped Topology
namespace OrderedPhases.Power.Six

private theorem barrier {c r : ℝ} (hr : 0 < r) (hr' : r < 3)
    (h : 1-r/3 ≤ Real.exp (-(c/27) * (r * (3-r)^2))) :
    c*(3-r)^3 ≤ 27 := by
  let y := c/27 * (r*(3-r)^2)
  rw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  have he := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y)
    (show 0 ≤ 1-r/3 by linarith)).trans h
  have ht : (c*(3-r)^3-27)*r ≤ 0 := by
    unfold y at he
    linear_combination 81 * he
  by_contra! hx
  exact (mul_pos (sub_pos.mpr hx) hr).not_ge ht

private theorem chord_near {t : ℝ} (h : 0 < t) (h' : t < Real.pi) :
    0 < chord (Circle.exp t)^2 := by
  apply sq_pos_of_ne_zero
  rw [chord, norm_ne_zero_iff]
  intro he
  have hi := congrArg Complex.im (sub_eq_zero.mp he)
  simp [Circle.coe_exp, Complex.exp_im] at hi
  exact (Real.sin_pos_of_pos_of_lt_pi h h').ne' hi

theorem sharp {c : ℝ}
    (h : ∀ z : Circle, value readout flatLaw (phase z) ≤
      Real.exp (-(c/27) * chord (z^3)^2)) : c ≤ 1 := by
  let r := fun t : ℝ => chord (Circle.exp t)^2
  have hc : Continuous r := by
    have he : r = fun t => 2 * (1 - ((Circle.exp t : Circle) : ℂ).re) :=
      funext fun _ => chord_eq _
    rw [he]
    exact continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp (continuous_subtypeVal.comp Circle.exp.continuous)))
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
    simpa [r, chord] using hh
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds Real.pi_pos)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * (3-r t)^3 ≤ 27 := by
    filter_upwards [ht, hp, hr.eventually (gt_mem_nhds (show (0:ℝ) < 3 by norm_num))]
      with t ht' hp' hb
    have hd := (flat_lower (Circle.exp t)).trans (h _)
    rw [chord_cube] at hd
    exact barrier (chord_near ht' hp') hb hd
  have hl : Tendsto (fun t => c*(3-r t)^3) (𝓝[>] (0 : ℝ)) (𝓝 (c*(3-0)^3)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hr).pow 3)
  linarith [le_of_tendsto hl hall]

end OrderedPhases.Power.Six
