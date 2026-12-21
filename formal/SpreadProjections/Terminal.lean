import SpreadProjections.Evaluate

/-! End-to-end finite local bound, from the observation tree to a scalar evaluation. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

open Real

namespace Tilt

variable {X Θ H F G : Type*} [Fintype X] [Fintype Θ] [Fintype H] [Fintype F] [Fintype G]
  {J b : ℕ} (D : Tilt (X × Θ) H J) (T : ReverseTree Θ F G J b)
  (ρ : Law X) (κ : Law Θ)

theorem local_integral (hμ : D.μ = ρ.pair κ)
    {B ε α R L C₁ C₂ c₁ c₂ : ℝ}
    (hr : 1 ≤ R) (hl : 1 < L) (hj : J = ⌊log R / log L⌋₊)
    (hp : 0 < B) (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε)
    (hα : 0 < α) (ha : α ≤ 1) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (useful : ℕ → X × Θ → Prop) (marked : ℕ → Θ → Prop)
    (ho : T.AngleWitness ρ κ useful marked (D.unstable ε))
    (hang : κ.mass (tooMarked J α marked) ≤ C₁ * R ^ (-c₁))
    (hspace : D.μ.mass (tooFew J α D.E useful) ≤ C₂ * R ^ (-c₂))
    {M : ℝ} (hm : 0 ≤ M) (Y : X × Θ → ℝ)
    (hy : ∀ x, D.E x → (Y x)^2 ≤ M^2 * D.A 0 x) :
    D.μ.ev (fun x => if D.E x then |Y x| else 0) ≤
      M * √(4*B*(C₁+C₂)/α + B*exp (decay α ε b)) *
        R ^ (-(exponent α ε L c₁ c₂ b / 2)) := by
  have hd := D.power_bound T ρ κ hμ hr hl hj hp hb he hα ha h₁ h₂ useful marked ho hang hspace
  exact D.evaluate_power hm (by positivity) (zero_lt_one.trans_le hr) Y hy hd

end Tilt

end SpreadProjections
