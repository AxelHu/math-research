import PinnedProfiles.Growth

/-! Explicit power saving in the presence of arbitrary root-dependent capacity profiles. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

open Real

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b)

def exponent (Γ : Type*) [Fintype Γ] (b : ℕ) (L ε a u η γ s h d c : ℝ) :=
  min (min c (η/3-γ)) (min (s-costExponent h d η γ) (loss Γ b ε a u η / log L))

theorem exponent_pos {L ε a u η γ s h d c : ℝ} (hl : 1 < L)
    (he : 0 < ε) (hu : 0 < u) (hη : 0 < η) (hc : 0 < c)
    (hg : γ < η/3) (hs : costExponent h d η γ < s) :
    0 < exponent Γ b L ε a u η γ s h d c := by
  exact lt_min (lt_min hc (sub_pos.mpr hg))
    (lt_min (sub_pos.mpr hs) (div_pos (loss_pos he hu hη) (log_pos hl)))

theorem weaken_power {R c z M : ℝ} (hr : 1 ≤ R) (hc : c ≤ z) (hm : 0 ≤ M) :
    M * R ^ (-z) ≤ M * R ^ (-c) :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr (neg_le_neg hc)) hm

theorem power_energy {B ε a u η L R₀ γ h d s c N M : ℝ}
    (admissible : Ω → Prop) (mid : ℕ → Ω → Prop)
    (hr : 1 ≤ R₀) (hl : 1 < L) (hj : J = ⌊log R₀ / log L⌋₊)
    (hγ : 2 ≤ L ^ γ) (hg : γ ≤ η/3) (hd : 0 ≤ d)
    (hcost : 0 ≤ costExponent h d η γ)
    (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (he : 0 < ε) (ha : 0 < a) (hu : 0 < u) (hη : 0 < η) (hh : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J)
    (hn : 0 ≤ N) (hglobal : T.μ.mass (discarded T.E admissible) ≤ N * R₀ ^ (-c))
    (hf : Fanout T.cell J (L ^ d)) (hmass : 0 ≤ M)
    (hleaf : Leaves T.μ T.cell (fun x => T.E x ∧ admissible x) J (M * R₀ ^ (-s)))
    (hprof : ∀ hδ : 0 < T.delta, ∃ P, Profile T.μ T.cell (fun x => T.E x ∧ admissible x)
      (eligible T R hδ mid (1/(L ^ d*L)) ε a u) J (L ^ (h*J)) P) :
    T.delta ≤ max (4*B*(N + L ^ (η/3-γ) + M)/(η/3)) (B * exp (loss Γ b ε a u η)) *
      R₀ ^ (-exponent Γ b L ε a u η γ s h d c) := by
  let z := exponent Γ b L ε a u η γ s h d c
  have h₁ : z ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : z ≤ η/3-γ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : z ≤ s-costExponent h d η γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : z ≤ loss Γ b ε a u η / log L := (min_le_right _ _).trans (min_le_right _ _)
  have hp := zero_lt_one.trans hl
  have hR := zero_lt_one.trans_le hr
  have ht : T.delta ≤ max (4*B*(N * R₀ ^ (-c) + 2^J * (1/L) ^ (η/3*J) +
      M * R₀ ^ (-s) * 2^J * L ^ (h*J) * (L ^ d) ^ (η*J))/(η/3))
      (B * exp (-(loss Γ b ε a u η) * J)) := by
    by_cases hj' : 0 < J
    · exact finite_energy T R admissible mid hj' hB hb he ha hu hη hh hm hglobal
        hf (one_le_rpow hl.le hd) hl.le hleaf (by positivity) hprof
    · apply le_trans _ (le_max_right _ _)
      rw [show (J:ℝ) = 0 by exact_mod_cast Nat.eq_zero_of_not_pos hj',mul_zero,exp_zero,mul_one,
        ← T.weight_total (le_refl J),← T.μ.ev_const B]
      exact T.μ.ev_mono fun x _ => T.weight_bound (hb x)
  apply ht.trans
  rw [max_mul_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · have hA := weaken_power hr h₁ hn
    have hL := (light_power hr hl hj hγ hg).trans
      (weaken_power hr h₂ (by positivity))
    have hM := (compression_power hr hl hj hγ hcost hmass).trans (weaken_power hr h₃ hmass)
    rw [div_mul_eq_mul_div (4*B*(N + L ^ (η/3-γ) + M)),
      mul_assoc (4*B) (N + L ^ (η/3-γ) + M),add_mul,add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hA hL) hM) (by positivity)) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (floor_decay hr hl (loss_pos he hu hη) h₄ hj) hB.le

end PinnedProfiles
