import FiniteHeightDeficit.Profile

/-! Strict concavity of the function used to average log slope lengths. -/

noncomputable section
namespace FiniteHeightDeficit
open Real Set Filter Topology

variable {p q x : ℝ}

theorem curvature_algebra (hpq : p.HolderConjugate q) (a b : ℝ) :
    a + a^2 - q*(b+b^2) - p*(a-b)^2 =
      (a-q*b)*(1-(a-q*b)/(q-1)) := by
  have hh := hpq.symm.sub_one_pos
  have hp : p = q / (q-1) := (eq_div_iff hh.ne').mpr (by linarith [hpq.mul_eq_add])
  rw [hp]
  field_simp
  ring

theorem profile_second (hpq : p.HolderConjugate q) (hx : 0 < x) :
    HasDerivAt (profileSlope p q)
      (-p * profile p q x * (difference q x * (1 - difference q x/(q-1)))) x := by
  have hb := (reciprocal_deriv (mul_pos hpq.symm.pos hx)).comp x
    ((hasDerivAt_id' x).const_mul q)
  have h := (((reciprocal_deriv hx).sub hb).const_mul p).mul (profile_deriv hpq hx)
  convert h using 1
  dsimp only [profileSlope,difference,Function.comp_apply,Pi.sub_apply]
  rw [← curvature_algebra hpq]
  ring

theorem profile_concave (hpq : p.HolderConjugate q) :
    StrictConcaveOn ℝ (Ioi 0) (profile p q) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi (0:ℝ))
    (fun x hx => (profile_deriv hpq hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx0 : 0 < x := hx
  have he : deriv (profile p q) =ᶠ[𝓝 x] profileSlope p q := by
    filter_upwards [lt_mem_nhds hx0] with y hy
    exact (profile_deriv hpq hy).deriv
  change deriv (deriv (profile p q)) x < 0
  rw [he.deriv_eq,(profile_second hpq hx0).deriv]
  obtain ⟨ha,hb⟩ := difference_range hpq.symm.lt hx0
  have hc := div_lt_one hpq.symm.sub_one_pos |>.mpr hb
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hpq.pos) (exp_pos _))
    (mul_pos ha (sub_pos.mpr hc))

end FiniteHeightDeficit
