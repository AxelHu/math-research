import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All finite levels of the logarithmic correction

At level r the clock is the r-fold logarithm, whose derivative
is the d_r of the paper. Every assertion about derivatives is on
a sufficiently late half-line, also when the level is zero.
-/

namespace CriticalAbsorption.Hierarchy

open Real Filter

noncomputable section

def clock : ℕ → ℝ → ℝ
  | 0 => id
  | r+1 => fun x ↦ log (clock r x)

def speed : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | r+1 => fun x ↦ speed r x / clock r x

def drift : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | r+1 => fun x ↦ drift r x + speed (r+1) x

def potential : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | r+1 => fun x ↦ potential r x + speed (r+1) x ^ 2

theorem clock_unbounded (r : ℕ) : Tendsto (clock r) atTop atTop := by
  induction r with
  | zero => exact tendsto_id
  | succ r ih => exact tendsto_log_atTop.comp ih

theorem identities (r : ℕ) :
    ∀ᶠ x in atTop, 0 < speed r x ∧
      HasDerivAt (clock r) (speed r x) x ∧
      HasDerivAt (speed r) (-(speed r x * drift r x)) x ∧
      HasDerivAt (drift r) (-(potential r x + drift r x^2)/2) x := by
  induction r with
  | zero =>
    filter_upwards with x
    simp only [speed, drift, potential, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, neg_zero, zero_div, clock]
    exact ⟨zero_lt_one, hasDerivAt_id x, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ r ih =>
    filter_upwards [ih, (clock_unbounded r).eventually (eventually_gt_atTop 0)] with x hx ht
    obtain ⟨hd, hc, hd', hp⟩ := hx
    have hdelta : HasDerivAt (speed (r+1)) (-(speed (r+1) x * drift (r+1) x)) x := by
      have he := hd'.div hc ht.ne'
      rw [show -(speed (r+1) x * drift (r+1) x) =
          (-(speed r x * drift r x) * clock r x - speed r x * speed r x) /
            (clock r x)^2 by
              rw [drift,speed]
              field_simp
              ring]
      exact he
    refine ⟨div_pos hd ht, hc.log ht.ne', hdelta, ?_⟩
    have hsum := hp.add hdelta
    rw [show -(potential (r+1) x + drift (r+1) x ^ 2) / 2 =
        -(potential r x + drift r x^2)/2 + -(speed (r+1) x * drift (r+1) x) by
          rw [potential,drift]
          ring]
    exact hsum

theorem riccati (r : ℕ) :
    ∀ᶠ x in atTop, 2 * deriv (drift r) x + drift r x ^ 2 = -potential r x := by
  filter_upwards [identities r] with x hx
  rw [hx.2.2.2.deriv]
  ring

def nearProfile (r : ℕ) (θ : ℝ) (x : ℝ) :=
  drift r x + (1+θ) * speed (r+1) x - speed (r+2) x

/-- The negative cross term supplies the reserve in the profile argument.
Here the barrier's last coefficient is b = 1 - θ². -/
theorem profile_identity (r : ℕ) (θ : ℝ) :
    ∀ᶠ x in atTop,
      2 * deriv (nearProfile r θ) x + nearProfile r θ x ^ 2 =
        -potential r x - (1-θ^2) * speed (r+1) x ^ 2 -
        2 * θ * speed (r+1) x * speed (r+2) x + 3 * speed (r+2) x ^ 2 := by
  filter_upwards [identities r, identities (r+1), identities (r+2)] with x h h' h''
  have hp := (h.2.2.2.add (h'.2.2.1.const_mul (1+θ))).sub h''.2.2.1
  have he : deriv (nearProfile r θ) x = _ := hp.deriv
  rw [he, nearProfile]
  simp only [drift]
  ring

end

end CriticalAbsorption.Hierarchy
