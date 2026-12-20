import WeightedSpectrum.AffineTrial

/-! The capped entropy score of the exact product law. Natural logarithms
are used in all three functionals, so the ratios are independent of base. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset

def shannon (T : Finset Label) (ν : Label → ℝ) : ℝ :=
  -(∑ g ∈ T, ν g * Real.log (ν g))

def duration (T : Finset Label) (ν : Label → ℝ) : ℝ :=
  ∑ g ∈ T, ν g * (-Real.log g.1)

def divergence (T : Finset Label) (ν p : Label → ℝ) : ℝ :=
  ∑ g ∈ T, ν g * (Real.log (ν g) - Real.log (p g))

def score (T : Finset Label) (ν p : Label → ℝ) : ℝ :=
  min 1 (shannon T ν / duration T ν) - (1/16) * divergence T ν p / duration T ν

private theorem log_atom_le {u N : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hN : 0 < N)
    (n : ℕ) : Real.log (u / N^n) ≤ -((n : ℝ) * Real.log N) := by
  rw [Real.log_div hu.ne' (by positivity), Real.log_pow]
  linarith only [Real.log_nonpos hu.le hu']

private theorem log_relative_le {u N δ p : ℝ} {n : ℕ}
    (hu : 0 < u) (hu' : u ≤ 1) (hN : 0 < N) (hδ : 0 < δ)
    (hp : (δ/N)^n ≤ p) :
    Real.log (u / N^n) - Real.log p ≤ -((n : ℝ) * Real.log δ) := by
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_div hδ.ne' hN.ne'] at hl
  linarith only [hl, log_atom_le hu hu' hN n]

namespace System
variable (S : System)

/-- The two pure classes have arithmetic mean time in the prescribed
proportions. This uses their actual slopes. -/
theorem trial_duration (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    {n : ℕ} (hn : 0 < n) :
    duration (S.trial n) (S.trialMass n) = n/3 * Real.log ((S.a : ℝ)*S.b) := by
  unfold duration
  rw [S.trial_split hc hs hn (H := -Real.log (S.highRatio^n))
    (L := -Real.log (S.lowRatio^n)) (fun _ hg => by rw [S.high_slope hg])
    (fun _ hg => by rw [S.low_slope hg])]
  rw [Real.log_pow, Real.log_pow, highRatio, lowRatio,
    Real.log_div S.a_real.ne' S.b_real.ne', Real.log_div one_ne_zero S.a_real.ne',
    Real.log_one, Real.log_mul S.a_real.ne' S.b_real.ne']
  ring

theorem trial_entropy (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    (hsq : S.a = S.d^2) {n : ℕ} (hn : 0 < n) :
    duration (S.trial n) (S.trialMass n) ≤ shannon (S.trial n) (S.trialMass n) := by
  rw [S.trial_duration hc hs hn, shannon, ← neg_le_neg_iff, neg_neg]
  have he := S.trial_le hc hs hn (f := fun g => Real.log (S.trialMass n g))
    (H := -((n : ℝ) * Real.log S.b)) (L := -((n : ℝ) * Real.log S.d))
    (fun _ hg => by
      simp only [S.trial_high hg]
      exact log_atom_le (by norm_num) (by norm_num) S.b_real n)
    (fun _ hg => by
      simp only [S.trial_low hs hn hg]
      exact log_atom_le (by norm_num) (by norm_num) S.d_real n)
  refine he.trans_eq ?_
  rw [Real.log_mul S.a_real.ne' S.b_real.ne', hsq, Nat.cast_pow, Real.log_pow]
  push_cast
  ring

theorem trial_divergence (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    {α : ℝ} (hα : 0 < α) (hβ : α < 1) {n : ℕ} (hn : 0 < n) :
    divergence (S.trial n) (S.trialMass n) (S.reference α n) ≤
      -(n/3 * Real.log (α*(1-α)^2)) := by
  have hd := sub_pos.mpr hβ
  have he := S.trial_le hc hs hn
    (f := fun g => Real.log (S.trialMass n g) - Real.log (S.reference α n g))
    (H := -((n : ℝ) * Real.log α)) (L := -((n : ℝ) * Real.log (1-α)))
    (fun g hg => by
      obtain ⟨w, hw, hmap, hwgt⟩ := S.high_realization α hg
      simp only [S.trial_high hg]
      exact log_relative_le (by norm_num) (by norm_num) S.b_real hα
        (hwgt.ge.trans (S.reference_ge hα.le hβ.le hw hmap)))
    (fun g hg => by
      obtain ⟨w, hw, hmap, hwgt⟩ := S.low_realization α hg
      simp only [S.trial_low hs hn hg]
      exact log_relative_le (by norm_num) (by norm_num) S.d_real hd
        (hwgt.ge.trans (S.reference_ge hα.le hβ.le hw hmap)))
  refine he.trans_eq ?_
  rw [Real.log_mul hα.ne' (by positivity), Real.log_pow]
  push_cast
  ring

end System
end WeightedSpectrum.Affine
