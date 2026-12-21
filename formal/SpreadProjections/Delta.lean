import SpreadProjections.TwoBudgets

/-! A finite, explicit decay estimate with no assumed large-Δ contradiction. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

theorem separate_cost {J : ℕ} (hj : 0 < J) {α B K Δ e : ℝ}
    (hα : 0 < α) (hb : 0 < B) (hk : 0 < K) (hd : 0 < Δ)
    (h : α * J ≤ α * J / 8 + J * (B / Δ * e) + K * log (B / Δ)) :
    Δ ≤ max (4*B*e / α) (B * exp (-(α / (2*K)) * J)) := by
  by_cases hs : Δ ≤ 4*B*e / α
  · exact hs.trans (le_max_left _ _)
  have hh : B / Δ * e ≤ α / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    linarith [(div_lt_iff₀ hα).mp (lt_of_not_ge hs)]
  have hh' : α / (2*K) * J ≤ log (B/Δ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*K)]
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) J),
      mul_pos hα (show (0:ℝ) < J by exact_mod_cast hj)]
  have he := exp_le_exp.mpr hh'
  rw [exp_log (div_pos hb hd), le_div_iff₀ hd, mul_comm] at he
  apply le_trans _ (le_max_right _ _)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact he

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

variable {F G : Type*} [Fintype H] [Fintype F] [Fintype G] {b : ℕ}
  (R : ReverseTree Ω F G J b)

def exceptionalMass (α : ℝ) (useful marked : ℕ → Ω → Prop) :=
  D.μ.mass (tooMarked J α marked) + D.μ.mass (tooFew J α D.E useful)

/-- The geometric obstruction is required on original paths. The angular
law is conditioned on the reverse observations, including the fixed source
and noise. There is no tilted probability or information estimate in the
hypotheses of this bound. -/
theorem terminal_bound {B ε α : ℝ} (hj : 0 < J) (hp : 0 < B)
    (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε) (hα : 0 < α) (ha : α ≤ 1)
    (useful marked : ℕ → Ω → Prop)
    (ho : R.Obstruction D.μ D.μ useful marked (D.unstable ε)) :
    D.delta ≤ max (4*B*D.exceptionalMass α useful marked / α)
      (B * exp (-(α / (2*rateCost b ε)) * J)) := by
  by_cases hd : 0 < D.delta
  · have hw : R.Obstruction (D.law hd) D.μ useful marked (D.unstable ε) :=
      fun i hi x hx => ho i hi x (D.ac hd x hx)
    have hc := D.combined R hd hb he hw
    have h1 := (D.law hd).useful_tally (J := J) ha (fun _ => D.supported hd) useful
    have h2 := (D.law hd).marked_tally (J := J) hα marked
    have h3 := mul_le_mul_of_nonneg_left (D.mass_control hd hb (tooMarked J α marked))
      (Nat.cast_nonneg (α := ℝ) J)
    have h4 := mul_le_mul_of_nonneg_left (D.mass_control hd hb (tooFew J α D.E useful))
      (Nat.cast_nonneg (α := ℝ) J)
    apply separate_cost hj hα hp (rateCost_pos b ε) hd
    unfold exceptionalMass
    linarith only [hc,h1,h2,h3,h4]
  · exact (le_of_not_gt hd).trans (le_max_of_le_right (by positivity))

end Tilt

end SpreadProjections
