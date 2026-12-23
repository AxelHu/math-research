import CutOverlaps.PacketGainRowObserved

/-! It suffices to check polynomial bounds on the row length and on
the logarithmic inverse loss of one packet. The threshold depends
only on the chosen exponent buffer, not on the packet. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)
open Filter

theorem room {ζ : ℝ} (hz : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ) := by
  have pos := mul_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (by linarith only [tiny] : 0 < 1-ζ)
  have little := (isLittleO_pow_exp_pos_mul_atTop 5 pos).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (4/ζ),little] with x hx big h
  refine ⟨hx,(div_le_iff₀' hz).mp big,le_trans ?_ (depth_ge _)⟩
  have nn : 0 ≤ x := by linarith only [hx]
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg nn 5),one_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_assoc] at h
  rw [Scale.resolution,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h

namespace Source

theorem row_bound {k l r : ℕ} {F : Cells (Path q.A)} {x ζ : ℝ}
    (known : (words q.A k).refines F)
    (uniform : q.Uniform F k (k * Components.tolerance (Scale.resolution x)))
    (inv : q.Inverse r) (per : (r:ℝ) ≤ x^2) (many : ((k+l:ℕ):ℝ) ≤ x^3)
    (small : ζ < 1/20)
    (fits : 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ)) :
    q.rowInfo k l F ((2+5*ζ)*x) ≤ (k+l:ℕ) * Scale.span q.track ζ x + 4 * three := by
  have count := many.trans ((pow_le_pow_right₀ (show 1 ≤ x by linarith only [fits.1])
    (show 3 ≤ 5 by decide)).trans fits.2.2)
  have pos : 0 ≤ x := by linarith only [fits.1]
  have cost := mul_le_mul per many (Nat.cast_nonneg _) (sq_nonneg _)
  rw [← Nat.cast_mul,← pow_add] at cost
  exact q.observed_bound known uniform inv fits.1 small fits.2.1
    (Nat.cast_le.mp count) (Nat.cast_le.mp (cost.trans fits.2.2))

end Source

end DistinctPressure.PacketGain
