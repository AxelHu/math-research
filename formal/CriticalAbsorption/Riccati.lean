import CriticalAbsorption.Hierarchy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Finite-time obstruction beyond the last logarithmic coefficient

The proof works directly on the original half-line. The arctangent
compensated by the logarithmic clock would be nonincreasing, but
the clock diverges and the arctangent is bounded from below.
-/

namespace CriticalAbsorption.Hierarchy

open Real Filter Set

noncomputable section

def phase (r : ℕ) (c : ℝ) (y : ℝ → ℝ) (x : ℝ) :=
  arctan ((y x - drift r x) / (c * speed r x)) + c/2 * clock r x

private theorem derivative_algebra {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (y y' p s : ℝ) :
    1/(1 + ((y-p)/(c*d))^2) *
      (((y' - (-(s+p^2)/2)) * (c*d) - (y-p) * (c * (-(d*p)))) / (c*d)^2) +
      c/2*d =
      (2*y' + y^2 + s + c^2*d^2) / (2*c*d*(1+((y-p)/(c*d))^2)) := by
  have h : 0 < 1+((y-p)/(c*d))^2 := by positivity
  field_simp
  ring

theorem phase_derivative (r : ℕ) {c : ℝ} (hc : 0 < c) (y : ℝ → ℝ) :
    ∀ᶠ x in atTop, ∀ u : ℝ, HasDerivAt y u x →
      HasDerivAt (phase r c y)
        ((2*u + y x^2 + potential r x + c^2 * speed r x^2) /
          (2*c*speed r x*(1+((y x-drift r x)/(c*speed r x))^2))) x := by
  filter_upwards [identities r] with x h
  intro u hu
  obtain ⟨hd,hl,hs,hp⟩ := h
  have he := (((hu.sub hp).div (hs.const_mul c) (mul_pos hc hd).ne').arctan).add
    (hl.const_mul (c/2))
  rw [← derivative_algebra hd hc]
  exact he

/-- There is no differentiable function satisfying the supercritical
Riccati inequality on an entire late half-line. The assertion holds
also at level zero, where the negative gap is constant. -/
theorem no_global_solution (r : ℕ) {κ : ℝ} (hκ : 0 < κ) (y : ℝ → ℝ) :
    ¬ ∀ᶠ x in atTop, DifferentiableAt ℝ y x ∧
      2 * deriv y x + y x^2 ≤ -potential r x - κ * speed r x^2 := by
  intro h
  let c := √κ
  have hc : 0 < c := sqrt_pos.mpr hκ
  have hsq : c ^ 2 = κ := sq_sqrt hκ.le
  have ha : ∀ᶠ x in atTop, DifferentiableAt ℝ (phase r c y) x ∧
      deriv (phase r c y) x ≤ 0 := by
    filter_upwards [h,identities r,phase_derivative r hc y] with x hx hlog hder
    have he := hder _ hx.1.hasDerivAt
    refine ⟨he.differentiableAt, ?_⟩
    rw [he.deriv, hsq]
    have hd := hlog.1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by positivity)
  obtain ⟨a,ha⟩ := eventually_atTop.mp ha
  have hm : AntitoneOn (phase r c y) (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun z hz ↦ (ha z hz).1.continuousAt.continuousWithinAt
    · exact fun z hz ↦ (ha z (interior_subset hz)).1.differentiableWithinAt
    · exact fun z hz ↦ (ha z (interior_subset hz)).2
  have hu := (clock_unbounded r).const_mul_atTop (show 0 < c/2 by positivity)
  obtain ⟨z,hz,hh⟩ := ((eventually_ge_atTop a).and
    (hu.eventually (eventually_gt_atTop (phase r c y a + π/2)))).exists
  have hupper := hm self_mem_Ici hz hz
  change phase r c y a + π/2 < c/2 * clock r z at hh
  unfold phase at hupper hh
  linarith [neg_pi_div_two_lt_arctan ((y z - drift r z)/(c*speed r z))]

end

end CriticalAbsorption.Hierarchy
