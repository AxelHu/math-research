import PinnedFourier.RecordsRoots
import PinnedFourier.RecordsTerminal

/-! The coarse mass estimate. The loss displayed here accounts for the
initial geometric count and the actual product of level losses. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

theorem fourth_rpow {z : ℝ} (hz : 0 ≤ z) : (z ^ (1 / 4 : ℝ))^4 = z := by
  rw [← Real.rpow_mul_natCast hz]
  norm_num

namespace Chain
variable {α V β : Type*} (L : Chain α V β) [DecidableEq α] [DecidableEq V] [DecidableEq β]

theorem fold_cost_four {n : ℕ} {F : Start α} {p C D : ℝ}
    (h : L.Legal n) (h₀ : F.Covers (L.active 0) p C) (h₁ : L.Terminal n D)
    (hp : 0 < p) (hs : L.mass 0 ≤ p) (hd : 0 ≤ D) :
    L.finalMass n ^ 4 ≤ 2^16 * C^32 * L.cumulative n * p^15 * D := by
  have hi : L.potential 0 ≤ 2^16 * C^32 * p^15 :=
    F.start_potential h₀ hp (h.pos 0 (Nat.zero_le _)).le hs
  calc
    _ ≤ L.potential n * D := L.terminal_four h₁ (h.pos n le_rfl).le hd
    _ ≤ (2^16 * C^32 * p^15 * L.cumulative n) * D :=
      mul_le_mul_of_nonneg_right ((L.iterate_bound h le_rfl).trans
        (mul_le_mul_of_nonneg_right hi (L.cumulative_nonneg h))) hd
    _ = _ := by ring

/-- The explicit loss before any asymptotic choices of scales. -/
def overhead (n : ℕ) (C : ℝ) : ℝ :=
  2^16 * C^32 * L.cumulative n

theorem overhead_nonneg {n : ℕ} (h : L.Legal n) (C : ℝ) : 0 ≤ L.overhead n C :=
  mul_nonneg (by positivity) (L.cumulative_nonneg h)

/-- A form with a separate ball constant B and scale D. -/
theorem fold_cost {n : ℕ} {F : Start α} {p C D B : ℝ}
    (h : L.Legal n) (h₀ : F.Covers (L.active 0) p C) (h₁ : L.Terminal n (B * D))
    (hp : 0 < p) (hs : L.mass 0 ≤ p) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    L.finalMass n ≤ (L.overhead n C * B) ^ (1 / 4 : ℝ) *
      p^4 * (D / p) ^ (1 / 4 : ℝ) := by
  have hh := mul_nonneg (L.overhead_nonneg h C) hb
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,fourth_rpow hh,fourth_rpow (div_nonneg hd hp.le)]
  apply (L.fold_cost_four h h₀ h₁ hp hs (mul_nonneg hb hd)).trans
  unfold overhead
  apply le_of_eq
  field_simp

end Chain
end PinnedFourier.Records
