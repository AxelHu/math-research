import PinnedProfiles.Path

/-! Spend the forward density and the summed reverse budget exactly once. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

open Real

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b) (hd : 0 < T.delta)

def loss (Γ : Type*) [Fintype Γ] (b : ℕ) (ε a u η : ℝ) : ℝ :=
  η / 3 / (2 * price Γ b ε a u)

theorem loss_pos {ε a u η : ℝ} (he : 0 < ε) (hu : 0 < u) (hη : 0 < η) :
    0 < loss Γ b ε a u η := by
  have hp := price_pos Γ b (a:=a) he hu
  unfold loss
  positivity

omit [Fintype Γ] [Fintype K] in
theorem expectation_alternative {ε a u p η : ℝ} {admissible : Ω → Prop}
    {mid : ℕ → Ω → Prop} (hη : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J) :
    η/3 * J ≤ (J:ℝ) * ((T.law hd).mass (discarded T.E admissible) +
      (T.law hd).mass (manyLight T.μ T.cell J p (η/3*J)) +
      (T.law hd).mass (kept T R hd admissible mid p ε a u η)) +
      (T.law hd).tally J (fun i x => ¬reliable T R hd ε a u i x) := by
  have h := (T.law hd).ev_mono fun _ hx =>
    path_alternative T R hd (ε:=ε) (a:=a) (u:=u) (p:=p) hη hm hx
  rw [Law.ev_const, Law.ev_add, Law.ev_scale, Law.ev_add, Law.ev_add,
    Law.ev_indicator, Law.ev_indicator, Law.ev_indicator,
    Law.ev_count _ _ (fun i x => ¬reliable T R hd ε a u i x)] at h
  exact h

theorem energy_alternative {B ε a u p η G V W : ℝ}
    {admissible : Ω → Prop} {mid : ℕ → Ω → Prop}
    (hj : 0 < J) (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (he : 0 < ε) (ha : 0 < a) (hu : 0 < u) (hη : 0 < η) (hh : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J)
    (hg : T.μ.mass (discarded T.E admissible) ≤ G)
    (hv : T.μ.mass (manyLight T.μ T.cell J p (η/3*J)) ≤ V)
    (hw : T.μ.mass (kept T R hd admissible mid p ε a u η) ≤ W) :
    T.delta ≤ max (4*B*(G+V+W)/(η/3)) (B * exp (-(loss Γ b ε a u η) * J)) := by
  apply separate_cost hj (by positivity : 0 < η/3) hB (price_pos Γ b (a:=a) he hu) hd
  have h₀ := expectation_alternative T R hd (ε:=ε) (a:=a) (u:=u) (p:=p) hh hm
  have hc := unreliable_tally T R hd hb he ha hu
  have hν (S : Ω → Prop) {v : ℝ} (hs : T.μ.mass S ≤ v) :
      (T.law hd).mass S ≤ B/T.delta * v :=
    (T.mass_control hd hb S).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hs := add_le_add (add_le_add (hν _ hg) (hν _ hv)) (hν _ hw)
  exact h₀.trans ((add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg J)) hc).trans
    (by rw [← mul_add, ← mul_add]; exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl))

end PinnedProfiles
