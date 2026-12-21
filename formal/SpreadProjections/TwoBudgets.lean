import SpreadProjections.Forward
import SpreadProjections.Accounting

/-! The forward and reverse bounds share one entropy budget. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

def rateCost (b : ℕ) (ε : ℝ) : ℝ :=
  max (128 * ((b:ℝ)+1)) ((16 * ((b:ℝ)+1) + 1) / log (1+ε))

theorem rateCost_pos (b : ℕ) (ε : ℝ) : 0 < rateCost b ε :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

variable {F G : Type*} [Fintype H] [Fintype F] [Fintype G] {b : ℕ}
  (R : ReverseTree Ω F G J b) (hd : 0 < D.delta)

theorem combined {B ε : ℝ} (hb : ∀ x, D.A J x ≤ B) (he : 0 < ε)
    {useful marked : ℕ → Ω → Prop}
    (ho : R.Obstruction (D.law hd) D.μ useful marked (D.unstable ε)) :
    (D.law hd).tally J useful ≤ (D.law hd).tally J marked +
      rateCost b ε * log (B / D.delta) := by
  let ν := D.law hd
  have hl : 0 < log (1+ε) := log_pos (by linarith)
  have hf : ν.kl D.μ + log (1+ε) * ν.tally J (D.unstable ε) ≤ log (B/D.delta) :=
    D.budget hd hb he
  have h1 := mul_le_mul_of_nonneg_left hf (rateCost_pos b ε).le
  have h2 := mul_le_mul_of_nonneg_right
    (show 128 * ((b:ℝ)+1) ≤ rateCost b ε from le_max_left _ _)
    (ν.kl_nonneg D.μ (D.ac hd))
  have h3 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hl).mp (show (16 * ((b:ℝ)+1) + 1) / log (1+ε) ≤ rateCost b ε
      from le_max_right _ _)) (ν.tally_nonneg J (D.unstable ε))
  apply (R.accounting ν D.μ (D.ac hd) ho).trans
  change _ ≤ ν.tally J marked + _
  linarith only [h1,h2,h3]

end Tilt

variable {Ω : Type*}

def tooMarked (J : ℕ) (α : ℝ) (marked : ℕ → Ω → Prop) (x : Ω) : Prop :=
  α * J / 8 ≤ count (range J) (fun i => marked i x)

def tooFew (J : ℕ) (α : ℝ) (E : Ω → Prop) (useful : ℕ → Ω → Prop) (x : Ω) : Prop :=
  E x ∧ count (range J) (fun i => useful i x) < α * J

namespace Law

variable [Fintype Ω] (ν : Law Ω) {J : ℕ} {α : ℝ}

theorem marked_tally (hα : 0 < α) (marked : ℕ → Ω → Prop) :
    ν.tally J marked ≤ α * J / 8 + J * ν.mass (tooMarked J α marked) := by
  rw [tally_eq, ← ν.ev_indicator, ← ev_scale, ← ν.ev_const (α * J / 8), ← ev_add]
  refine ν.ev_mono fun x _ => ?_
  by_cases h : tooMarked J α marked x
  · rw [mark,if_pos h,mul_one]
    have hn := count_le (range J) (fun i => marked i x)
    rw [card_range] at hn
    exact hn.trans (le_add_of_nonneg_left (by positivity))
  · rw [mark,if_neg h,mul_zero,add_zero]
    exact le_of_not_ge h

theorem useful_tally (hα : α ≤ 1) {E : Ω → Prop}
    (hs : ∀ x, 0 < ν.w x → E x) (useful : ℕ → Ω → Prop) :
    α * J ≤ ν.tally J useful + J * ν.mass (tooFew J α E useful) := by
  rw [tally_eq, ← ν.ev_indicator, ← ev_scale, ← ν.ev_const (α * J), ← ev_add]
  refine ν.ev_mono fun x hx => ?_
  by_cases h : tooFew J α E useful x
  · rw [mark,if_pos h,mul_one]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg J) hα).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => mark_nonneg _))
  · rw [mark,if_neg h,mul_zero,add_zero]
    exact le_of_not_gt fun hh => h ⟨hs x hx,hh⟩

end Law

end SpreadProjections
