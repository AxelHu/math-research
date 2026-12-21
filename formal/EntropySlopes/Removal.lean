import EntropySlopes.Cells
import Mathlib.Tactic.FieldSimp

/-!
# One mass range with a large remainder after every small deletion

Instead of taking a supremum over all restrictions, repeatedly split
off a piece of small score. If this never fails, even the whole
population has score strictly below the chosen level.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem robust_remainder {μ : α → ℝ} {B : Finset α → ℝ} {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hbig : t ≤ B univ)
    (hsmall : ∀ S, mass μ S ≤ p/2 → B S ≤ 3*t/4)
    (hsplit : ∀ E S, S ⊆ E → B E ≤ B (E \ S) + B S) :
    ∃ k : ℕ, ∃ E, mass μ E ≤ p * 2^k ∧
      ∀ S ⊆ E, mass μ S ≤ p * 2^k / 2 →
        t / (8 * 2^k) ≤ B (E \ S) := by
  by_contra! h
  have hbound (k : ℕ) (E : Finset α) (hE : mass μ E ≤ p * 2^k) :
      B E + t/(8 * 2^k) ≤ t := by
    induction k generalizing E with
    | zero =>
      obtain ⟨S, hS, hm, hr⟩ := h 0 E hE
      simp only [pow_zero, mul_one] at hm hr ⊢
      linarith only [hsmall S hm, hr, hsplit E S hS]
    | succ k ih =>
      obtain ⟨S, hS, hm, hr⟩ := h (k+1) E hE
      rw [pow_succ] at hm
      have h' := ih S (by linarith)
      have he : t / (8*2^k) = 2 * (t / (8*2^(k+1))) := by
        rw [pow_succ]
        ring
      linarith only [hr, hsplit E S hS, he, h']
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (mass μ univ / p) (by norm_num : (1:ℝ) < 2)
  have hk' : mass μ univ ≤ p * 2^k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp hk).le
  linarith only [hbound k univ hk', hbig, show 0 < t/(8*2^k) by positivity]

/-- The normalization is chosen so that the graph input is 2η
at population mass w, with w = p · 2^k. -/
def densityLevel (k : ℕ) : ℝ := 1 / (2:ℝ)^(7*k+13)

theorem densityLevel_pos (k : ℕ) : 0 < densityLevel k := by
  unfold densityLevel
  positivity

theorem level_identity (p : ℝ) (k : ℕ) :
    2 * densityLevel k * (p*2^k)^3 = p^3 / (8*2^k)^4 := by
  unfold densityLevel
  rw [pow_add, Nat.mul_comm 7, pow_mul]
  have ht : (2:ℝ)^k ≠ 0 := by positivity
  field_simp
  ring

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem energy_remainder {μ : α → ℝ} {f : α → G} {L p : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hL : 0 < L) (hcap : Cap μ f L) (hp : 0 < p)
    (hbig : p^3 ≤ cellEnergy μ f L univ) :
    ∃ k : ℕ, ∃ E, mass μ E ≤ p * 2^k ∧
      ∀ S ⊆ E, mass μ S ≤ p * 2^k / 2 →
        2 * densityLevel k * (p*2^k)^3 ≤ cellEnergy μ f L (E \ S) := by
  let t := score μ f L univ
  have h₀ : p^3 ≤ t^4 := hbig.trans_eq (score_four hL.le μ f univ).symm
  have ht : 0 < t := by
    by_contra! h
    have hz := le_antisymm h (score_nonneg μ f L univ)
    rw [hz, zero_pow (by decide : 4 ≠ 0)] at h₀
    exact not_lt_of_ge h₀ (by positivity)
  have hsmall (S : Finset α) (hm : mass μ S ≤ p/2) : score μ f L S ≤ 3*t/4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [score_four hL.le]
    apply (cellEnergy_le hμ hL.le hcap S).trans
    apply (pow_le_pow_left₀ (mass_nonneg hμ S) hm 3).trans
    linarith only [h₀, show 0 < p^3 by positivity]
  obtain ⟨k,E,hE,h⟩ := robust_remainder hp ht (le_refl (score μ f L univ)) hsmall
    (fun _ _ h => score_split h)
  refine ⟨k,E,hE,fun S hS hm => ?_⟩
  rw [level_identity, ← score_four hL.le]
  have hh := pow_le_pow_left₀ (by positivity) (h S hS hm) 4
  rw [div_pow] at hh
  exact (div_le_div_of_nonneg_right h₀ (by positivity)).trans hh

end EntropySlopes
