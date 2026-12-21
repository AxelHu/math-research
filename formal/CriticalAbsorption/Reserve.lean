import CriticalAbsorption.Hierarchy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A deterministic reserve below the critical barrier

Use x = log t and divide all distances by h*. The cost integral
may have any additive constant. At every logarithmic level the
most restrictive surviving coefficient is one. For this choice
the exact derivative dominates the next squared speed.
-/

namespace CriticalAbsorption.Hierarchy

open Real Filter Set

noncomputable section

def radius (x : ℝ) := exp (x / 3)

def rate (r : ℕ) (x : ℝ) := radius x / (6 * (1 + drift (r+1) x)^2)

def surplus (r : ℕ) (I : ℝ → ℝ) (x : ℝ) :=
  radius x * (3/2 * (1 - potential r x) - (1 + drift (r+1) x)) - I x

def reserve (r : ℕ) (x : ℝ) := radius x * speed (r+1) x ^ 2

theorem radius_derivative (x : ℝ) : HasDerivAt radius (radius x / 3) x := by
  have h := ((hasDerivAt_id x).div_const 3).exp
  simpa only [id, mul_one_div, radius] using h

theorem drift_nonneg (r : ℕ) : ∀ᶠ x in atTop, 0 ≤ drift r x := by
  induction r with
  | zero => exact Eventually.of_forall fun _ ↦ le_rfl
  | succ r ih =>
    filter_upwards [ih, identities (r+1)] with x h h'
    exact add_nonneg h h'.1.le

theorem potential_falls (r : ℕ) : ∀ᶠ x in atTop,
    ∃ u : ℝ, u ≤ 0 ∧ HasDerivAt (potential r) u x := by
  induction r with
  | zero => exact Eventually.of_forall fun x ↦ ⟨0,le_rfl,hasDerivAt_const x 0⟩
  | succ r ih =>
    filter_upwards [ih, identities (r+1),drift_nonneg (r+1)] with x h h' hp
    obtain ⟨u,hu,hd⟩ := h
    have hh := h'.2.2.1.pow 2
    have he : ((2 : ℕ) : ℝ) * speed (r+1) x ^ (2-1) *
        -(speed (r+1) x * drift (r+1) x) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (pow_nonneg h'.1.le _)) (neg_nonpos.mpr (mul_nonneg h'.1.le hp))
    exact ⟨_, add_nonpos hu he, hd.add hh⟩

private theorem reserve_algebra {p u a : ℝ} (hp : 0 ≤ p) (hu : u ≤ 0) (ha : 0 < a)
    (s d : ℝ) :
    a * d^2 / 2 ≤
      a / 3 * (3/2 * (1 - s) - (1 + p)) +
        a * (3/2 * (0-u) - (0 + (-(s + d^2 + p^2)/2))) - a / (6 * (1+p)^2) := by
  have he : a / 3 * (3/2 * (1 - s) - (1 + p)) +
        a * (3/2 * (0-u) - (0 + (-(s + d^2 + p^2)/2))) - a / (6 * (1+p)^2) =
      a * d^2 / 2 + (a * p^3 * (4+3*p) / (6*(1+p)^2) + 3/2*a*(-u)) := by
    have ht : 0 < 1+p := by positivity
    field_simp
    ring
  rw [he]
  have : 0 ≤ -u := neg_nonneg.mpr hu
  exact le_add_of_nonneg_right (by positivity)

theorem surplus_derivative (r : ℕ) (I : ℝ → ℝ)
    (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x) :
    ∀ᶠ x in atTop, ∃ u : ℝ, reserve r x / 2 ≤ u ∧ HasDerivAt (surplus r I) u x := by
  filter_upwards [hI, potential_falls r, drift_nonneg (r+1), identities (r+1)]
    with x hi hs hp h
  obtain ⟨v,hv,hv'⟩ := hs
  have hz := (((hasDerivAt_const x (1:ℝ)).sub hv').const_mul (3/2)).sub
    ((hasDerivAt_const x (1:ℝ)).add h.2.2.2)
  have he := ((radius_derivative x).mul hz).sub hi
  refine ⟨_, ?_, he⟩
  rw [potential]
  exact reserve_algebra hp hv (exp_pos _) _ _

theorem reserve_derivative (r : ℕ) :
    ∀ᶠ x in atTop, ∃ u : ℝ, u ≤ reserve r x / 3 ∧ HasDerivAt (reserve r) u x := by
  filter_upwards [drift_nonneg (r+1), identities (r+1)] with x hp h
  have he := (radius_derivative x).mul (h.2.2.1.pow 2)
  refine ⟨_, ?_, he⟩
  norm_num [reserve]
  have hr : 0 < radius x := exp_pos _
  nlinarith only [mul_nonneg hr.le (mul_nonneg (sq_nonneg (speed (r+1) x)) hp)]

/-- The lower barrier at b = 1 pays for the whole reserve, up to an
additive constant. The bound includes r = 0 as a special case. -/
theorem reserve_bound (r : ℕ) (I : ℝ → ℝ)
    (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x) :
    ∃ C : ℝ, ∀ᶠ x in atTop, reserve r x - C ≤ surplus r I x := by
  let f := fun x ↦ surplus r I x - reserve r x
  have ha : ∀ᶠ x in atTop, DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x := by
    filter_upwards [surplus_derivative r I hI,reserve_derivative r] with x hs hr
    obtain ⟨u,hu,hd⟩ := hs
    obtain ⟨v,hv,hv'⟩ := hr
    have he := hd.sub hv'
    have hm : 0 ≤ reserve r x := mul_nonneg (exp_pos _).le (sq_nonneg _)
    exact ⟨he.differentiableAt, he.deriv.symm ▸ (show 0 ≤ u-v by linarith)⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp ha
  have hm : MonotoneOn f (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact fun z hz ↦ (ha z hz).1.continuousAt.continuousWithinAt
    · exact fun z hz ↦ (ha z (interior_subset hz)).1.differentiableWithinAt
    · exact fun z hz ↦ (ha z (interior_subset hz)).2
  refine ⟨-f a, ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  have hh := hm self_mem_Ici hx hx
  change f a ≤ surplus r I x - reserve r x at hh
  linarith

end

end CriticalAbsorption.Hierarchy
