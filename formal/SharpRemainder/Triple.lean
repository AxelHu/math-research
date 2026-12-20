import SharpRemainder.Leading

/-! The third elementary symmetric coefficient controls the negative
part of the quadratic term once the total ratio mass exceeds two. -/

namespace SharpRemainder

theorem pair_triple {s E H f : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ E) (hh : 0 ≤ H) (hh' : 1-s ≤ H)
    (hf : 0 ≤ f) (hc : (s-2)*E ≤ 3*f) :
    0 ≤ E*residual s H + (7*s/3+1+H/2)*f := by
  rcases le_total s 1 with h | h
  · have hp : 0 ≤ residual s H := le_trans (by norm_num) (residual_small hs h hh')
    positivity
  have hr := mul_le_mul_of_nonneg_left (residual_large h hh) he
  rcases le_total s 2 with h2 | h2
  · have hn : 0 ≤ 2-s := sub_nonneg.mpr h2
    have hp : 0 ≤ E*residual s H := le_trans (by positivity) hr
    exact add_nonneg hp (by positivity)
  have hp : 0 ≤ s-2 := sub_nonneg.mpr h2
  have hm : 0 ≤ (s-2)*(41*s+17)*E := by positivity
  have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 7*s/3+1 by positivity)
  linarith [mul_nonneg hh hf]

theorem leading_lower {s E H f g : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ E) (hh : 0 ≤ H) (hh' : 1-s ≤ H)
    (hf : 0 ≤ f) (hc : (s-2)*E ≤ 3*f)
    (hg : 0 ≤ g) (hd : 2*first s H ≤ E) :
    11/54 * envelope s E H ≤ leading s E H f g := by
  apply sub_nonneg.mp
  rw [difference]
  have hd' := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ E/2 + 11*s*(1+s)/27 by positivity)
  linarith [pair_triple hs he hh hh' hf hc]

theorem leading_attained :
    leading 2 1 0 0 0 = 11/54 * envelope 2 1 0 := by
  unfold leading envelope first
  ring

end SharpRemainder
