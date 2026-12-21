import PinnedProfiles.Grids

/-! A single tilt controls instability and every failed reverse test. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

def price (Γ : Type*) [Fintype Γ] (b : ℕ) (ε a u : ℝ) :=
  max (slots Γ b * a⁻¹) ((1 + slots Γ b * u⁻¹) / log (1+ε))

theorem slots_nonneg (Γ : Type*) [Fintype Γ] (b : ℕ) : 0 ≤ slots Γ b := by
  unfold slots
  positivity

theorem price_pos (Γ : Type*) [Fintype Γ] (b : ℕ) {ε a u : ℝ} (he : 0 < ε)
    (hu : 0 < u) : 0 < price Γ b ε a u := by
  have hs := slots_nonneg Γ b
  have hl := Real.log_pos (show 1 < 1+ε by linarith)
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b) (hd : 0 < T.delta)

def reliable (ε a u : ℝ) (i : ℕ) (x : Ω) : Prop :=
  T.stable ε i x ∧ tested R (T.law hd) T.μ (T.unstable ε) a u i x

theorem unreliable_tally {B ε a u : ℝ} (hb : ∀ x, T.A J x ≤ B)
    (he : 0 < ε) (ha : 0 < a) (hu : 0 < u) :
    (T.law hd).tally J (fun i x => ¬ reliable T R hd ε a u i x) ≤
      price Γ b ε a u * log (B/T.delta) := by
  let ν := T.law hd
  let fail (i : ℕ) (x : Ω) := ¬ tested R ν T.μ (T.unstable ε) a u i x
  have hsub (i : ℕ) : ν.mass (fun x => ¬reliable T R hd ε a u i x) ≤
      ν.mass (T.unstable ε i) + ν.mass (fail i) := by
    apply le_trans _ (ν.mass_or (T.unstable ε i) (fail i))
    apply ν.mass_mono
    intro x hx
    by_cases hs : T.stable ε i x
    · exact Or.inr (fun h => hx ⟨hs,h⟩)
    · exact Or.inl hs
  have hbound : ν.tally J (fun i x => ¬reliable T R hd ε a u i x) ≤
      ν.tally J (T.unstable ε) + ν.tally J fail := by
    unfold Law.tally
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => hsub i
  have ht : ν.tally J fail ≤ slots Γ b * (a⁻¹ * ν.kl T.μ + u⁻¹ * ν.tally J (T.unstable ε)) :=
    all_tests R ν T.μ (T.unstable ε) ha hu (T.ac hd)
  have hl : 0 < log (1+ε) := log_pos (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right
    (show slots Γ b * a⁻¹ ≤ price Γ b ε a u from le_max_left _ _)
    (ν.kl_nonneg T.μ (T.ac hd))
  have h₂ := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hl).mp (show (1 + slots Γ b * u⁻¹) / log (1+ε) ≤ price Γ b ε a u
      from le_max_right _ _)) (ν.tally_nonneg J (T.unstable ε))
  have h₃ : ν.kl T.μ + log (1+ε) * ν.tally J (T.unstable ε) ≤ log (B/T.delta) :=
    T.budget hd hb he
  apply hbound.trans
  linarith only [ht,h₁,h₂,mul_le_mul_of_nonneg_left h₃ (price_pos Γ b (a:=a) he hu).le]

end PinnedProfiles
