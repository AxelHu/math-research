import PinnedProfiles.Margins

/-! Finite decay with exact rank savings and moving costs, including the stretched-exponential regime. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

open Real

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J n D₀ c m : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J (width c m))

theorem ranked_energy {B d κ v e ζ ε a u q ℓ s δ : ℝ} (noise : Ω → Prop)
    (hw : Window n D₀ c m J) (ht : (D₀:ℝ) + width c m ≤ n/3) (hj : 1 ≤ ζ*J)
    (hd : 0 ≤ d) (hk : 0 ≤ κ) (he : 0 ≤ e) (hv : v ≤ d-1)
    (hz : 0 < ζ) (hz' : 18*ζ ≤ 1) (hε : 0 < ε) (ha : 0 < a) (hu : 0 < u)
    (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (hm : Margins n c m J d κ v e ζ s δ ℓ q)
    (hn : T.μ.mass noise ≤ two (q-7*ζ*n))
    (hf : Fanout T.cell J (two (d*width c m)))
    (hl : Leaves T.μ T.cell T.E J (two (ℓ-(s-1-δ)*n)))
    (hs : Spatial T R noise n D₀ d κ v e ζ ε a u) :
    T.delta ≤ max (2*B/ζ * two (-ζ*n))
      (B * exp (-(loss Γ (width c m) ε a u (18*ζ)) * J)) := by
  apply (band_energy T R noise hw ht hj hd hk he hv hz hz' hε ha hu hB hb hn hf
    (two_pos _).le hl hs).trans
  refine max_le_max ?_ le_rfl
  have h := add_le_add (add_le_add (noise_margin hm.noise)
    (light_margin hz hm.light (hw.enough_time ht))) (count_margin hw hd hz hm.counting)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4*B by positivity)) (show 0 ≤ 18*ζ/3 by positivity)).trans_eq
    (by field_simp;ring)

/-- The right side follows for any target exponent t whose two numerical
margins hold. In the block argument t may be taken as n^(2/3). -/
theorem stretch {Γ : Type*} [Fintype Γ] {b J n : ℕ}
    {Δ B ζ ε a u t : ℝ} (hB : 0 < B) (hz : 0 < ζ) (he : 0 < ε) (hu : 0 < u)
    (h : Δ ≤ max (2*B/ζ * two (-ζ*n)) (B * exp (-(loss Γ b ε a u (18*ζ)) * J)))
    (h₁ : log (2*B/ζ) + t ≤ log 2 * ζ * n)
    (h₂ : (log B + t) * price Γ b ε a u ≤ 3 * ζ * J) :
    Δ ≤ exp (-t) := by
  apply h.trans
  apply max_le
  · rw [two,rpow_def_of_pos (by norm_num), ← exp_log (show 0 < 2*B/ζ by positivity),
      ← exp_add,exp_le_exp]
    linarith
  · have hp := price_pos Γ b (a:=a) he hu
    have ha : log B + t ≤ loss Γ b ε a u (18*ζ)*J := by
      rw [loss,div_mul_eq_mul_div _ (2 * price Γ b ε a u),le_div_iff₀ (by positivity)]
      linarith
    rw [← exp_log hB, ← exp_add,exp_le_exp]
    linarith

end PinnedProfiles
