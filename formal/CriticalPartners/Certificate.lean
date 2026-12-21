import CriticalPartners.Array

/-! Finite certificates for the two opposing outcomes on the same digit schedule. -/

noncomputable section

namespace CriticalPartners

open Finset Filter Real
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second law inside a parent of original mass m may be arbitrarily restricted.
The first bound pays for deleting all heavy cells. The second is the retained
bound for any cluster of B fine cubes, using the original parent mass. -/
def LightCertificate (p : ι → ℝ) (r a A : ℝ) : Prop :=
  ∀ (m : ℝ) (η : (ι → Bool) → ℝ), 0 ≤ m → (∀ x, η x ≤ m * mass p x) →
    (∑ x ∈ heavy p r, η x ≤ m * exp (-(a ^ 2) / (16 * A))) ∧
    ∀ (S : Finset (ι → Bool)) (B : ℝ), S ⊆ light p r → (S.card : ℝ) ≤ B →
      ∑ x ∈ S, η x ≤ B * (m * (2 : ℝ) ^ (-r))

/-- The full-prefix cover uses at most 2^r cells with exponentially small loss. -/
def CoverCertificate (p : ι → ℝ) (r a A : ℝ) : Prop :=
  ((heavy p r).card : ℝ) ≤ (2 : ℝ) ^ r ∧
    1 - exp (-(a ^ 2) / (16 * A)) ≤ ∑ x ∈ heavy p r, mass p x

def Certificate (p : ι → ℝ) (s R a A : ℝ) : Prop :=
  (s = 1 → LightCertificate p (R + a) a A) ∧
  (s = -1 → CoverCertificate p (R - a) a A)

theorem from_gap {p : ι → ℝ} {A a s R : ℝ} (hp : ∀ i, FairRange (p i))
    (hA : 0 < A) (hcard : (Fintype.card ι : ℝ) ≤ A)
    (ha : 0 < a) (ha' : a ≤ 2 * A) (hgap : 2 * a ≤ s * (meanBits p - R)) :
    Certificate p s R a A := by
  constructor
  · rintro rfl m η hm hη
    exact ⟨removed_weight hp hA hcard ha ha' (by linarith) hm hη,
      fun S _ hS hB => retained_weight hp hm hη S hS hB⟩
  · rintro rfl
    exact heavy_cover hp hA hcard ha ha' (by linarith)

variable {ρ : ℕ → ℝ} {t τ s : ℝ} {D : ℕ} {q : ℝ → ℝ}

/-- End-to-end finite implication from the first nonzero analytic coefficient
(or the fallback sign) to the appropriate cell bound. There is just one
constant for all starts, lengths, and eligible deviations. -/
theorem analytic_certificate (hr : Tendsto ρ atTop (𝓝[>] 0))
    (hm : Antitone ρ) (hp : ∀ i, 0 < ρ i) (hb : ∀ i, ρ i ≤ 1)
    (ht : 0 ≤ t) (ht' : t < D) (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hτ : |τ| = 1) (hs : |s| = 1)
    (hside : GermSide (fun x => excess t x (q x)) τ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j n L : ℕ) (a : ℝ), j ≤ n → 0 < n → n ≤ 2 ^ L →
      0 < a → 2 * a + (D * (L : ℝ) ^ 2 + C) ≤ ((n - j : ℕ) : ℝ) * guard (ρ n) / 2 →
      Certificate (array (rate D t τ ρ) (probability q ρ) j n) s
        ((n - j : ℕ) * t) a ((n : ℝ) * D) := by
  obtain ⟨C, hC, hwin⟩ := analytic_window hr hm hp hb ht ht' hq hq₀ hτ hs hside
  refine ⟨C, hC, fun j n L a hjn hn hL ha hgap => ?_⟩
  have hd : 0 < D := by exact_mod_cast (lt_of_le_of_lt ht ht')
  have h₁ : guard (ρ n) ≤ 1 := by
    exact rpow_le_one (hp n).le (hb n) (by norm_num)
  have h₂ : ((n - j : ℕ) : ℝ) * guard (ρ n) ≤ (n : ℝ) * D := by
    calc
      _ ≤ ((n - j : ℕ) : ℝ) := mul_le_of_le_one_right (by positivity) h₁
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)
  apply from_gap (array_range _ _ _ _ _) (by positivity)
  · exact_mod_cast array_count (rate_nonneg D t τ ρ) (rate_bound D t τ ρ) j n
  · exact ha
  · linarith [show 0 ≤ (D : ℝ) * (L : ℝ) ^ 2 by positivity]
  · rw [array_mean]
    linarith only [hgap, hwin j n L hjn hL]

end CriticalPartners
