import PinnedProfiles.Parameters

/-! From the finite conditional estimates and microscopic covers to root-energy decay. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J n D₀ c m : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J (width c m))

/-- The logarithmic instability threshold is L^{-C}. The two reverse tests
use τ^8 and τ^4, while the accumulated radial failures allow n/m². The common
power P absorbs all scale-independent multiplicative constants. -/
structure BandInput (noise : Ω → Prop) (n D₀ : ℕ) (d κ v s δ ζ C : ℝ) (P : ℕ) : Prop where
  terminal : ∀ x, T.A J x ≤ two ((P:ℝ)*width c m)
  tail : T.μ.mass noise ≤ two ((P:ℝ)*width c m - 7*ζ*n)
  children : Fanout T.cell J (two (d*width c m))
  leaves : Leaves T.μ T.cell T.E J (two ((P:ℝ)*width c m - (s-1-δ)*n))
  geometry : Spatial T R noise n D₀ d κ v ((n:ℝ)/m^2) ζ
    (two (-(C*width c m))) (two (-(8*m))) (two (-(4*m)))


theorem strict_stretch {b J n : ℕ} {Δ B ζ ε a u t : ℝ}
    (hB : 0 < B) (hz : 0 < ζ) (he : 0 < ε) (hu : 0 < u)
    (h : Δ ≤ max (2*B/ζ * two (-ζ*n)) (B * exp (-(loss Γ b ε a u (18*ζ)) * J)))
    (h₁ : log (2*(2*B)/ζ) + t ≤ log 2 * ζ * n)
    (h₂ : (log (2*B) + t) * price Γ b ε a u ≤ 3 * ζ * J) :
    Δ < exp (-t) := by
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    show 2*(2*B/ζ * two (-ζ*n)) = 2*(2*B)/ζ * two (-ζ*n) by ring,
    ← mul_assoc 2 B (exp _)] at hh
  have ht := stretch (by positivity) hz he hu hh h₁ h₂
  linarith only [ht,exp_pos (-t)]

theorem moving_energy {P : ℕ} {d κ v s δ ζ C : ℝ} {noise : Ω → Prop}
    (U : Block n D₀ c m J ζ d κ P) (G : Gaps d v s δ ζ c)
    (hk : 0 ≤ κ) (hc : 0 ≤ C) (hp : (gridCost Γ:ℝ)+9+C ≤ P)
    (F : BandInput T R noise n D₀ d κ v s δ ζ C P) :
    T.delta < exp (-((n:ℝ) ^ (2/3:ℝ))) := by
  have hP := power_min hc hp
  have ht := U.early G.dim G.pos G.tiny hP
  have hj := U.enough G.dim G.pos G.tiny hP
  have hm := U.margins G.dim hk G.pos hP G.length G.gap (exp_budget U.slow) (exp_budget U.slow)
  have hb := two_pos ((P:ℝ)*width c m)
  have ha := ranked_energy T R noise U.window ht hj G.dim hk (by positivity) G.rank G.pos
    G.tiny (two_pos _) (two_pos _) (two_pos _) hb F.terminal hm F.tail F.children F.leaves F.geometry
  have hl : log (2 * two ((P:ℝ)*width c m)) ≤ scale n := by
    rw [log_mul (by norm_num) hb.ne']
    linarith only [U.slow,log_le_sub_one_of_pos hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply strict_stretch hb G.pos (two_pos _) (two_pos _) ha
  · exact stretch_left (by positivity) G.pos U.scaleOne U.logStart hl U.logEnd
  · have hprice := (many_price Γ U.window.positive (width_ge c m) hc).trans
      ((two_mono (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))).trans U.slow)
    exact stretch_right G.pos U.scaleOne hl (price_pos Γ _ (two_pos _) (two_pos _)).le
      hprice U.window.width_pos (U.small hP) (U.window.enough_time ht)
      (by linarith only [G.dim,U.space])

end PinnedProfiles
