import SpreadProjections.Scale

/-! A finite terminal-scale theorem including the case J=0. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

namespace Tilt

variable {X Θ H F G : Type*} [Fintype X] [Fintype Θ] [Fintype H] [Fintype F] [Fintype G]
  {J b : ℕ} (D : Tilt (X × Θ) H J) (T : ReverseTree Θ F G J b)
  (ρ : Law X) (κ : Law Θ)

theorem power_bound (hμ : D.μ = ρ.pair κ)
    {B ε α R L C₁ C₂ c₁ c₂ : ℝ}
    (hr : 1 ≤ R) (hl : 1 < L) (hj : J = ⌊log R / log L⌋₊)
    (hp : 0 < B) (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε)
    (hα : 0 < α) (ha : α ≤ 1) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (useful : ℕ → X × Θ → Prop) (marked : ℕ → Θ → Prop)
    (ho : T.AngleWitness ρ κ useful marked (D.unstable ε))
    (hang : κ.mass (tooMarked J α marked) ≤ C₁ * R ^ (-c₁))
    (hspace : D.μ.mass (tooFew J α D.E useful) ≤ C₂ * R ^ (-c₂)) :
    D.delta ≤ (4*B*(C₁+C₂)/α + B*exp (decay α ε b)) * R ^ (-exponent α ε L c₁ c₂ b) := by
  apply combine_powers hr hl hj hα hp h₁ h₂ hang hspace
  by_cases hj' : 0 < J
  · exact D.independent_bound T ρ κ hμ hj' hp hb he hα ha useful marked ho
  · have hz : J = 0 := Nat.eq_zero_of_not_pos hj'
    apply le_trans _ (le_max_right _ _)
    rw [show (J:ℝ) = 0 by exact_mod_cast hz, mul_zero, exp_zero, mul_one, ← D.weight_total (le_refl J),
      ← D.μ.ev_const B]
    exact D.μ.ev_mono fun x _ => D.weight_bound (hb x)

end Tilt

end SpreadProjections
