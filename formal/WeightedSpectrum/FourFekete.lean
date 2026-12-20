import WeightedSpectrum.FourRows
import Mathlib.Analysis.Subadditive

/-! Quantitative supermultiplicativity of the spatial power sums. The
error is independent of both resolutions and of all exact overlaps. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset MeasureTheory
open Affine (root root_nonneg powerSum dyadic bins in_bins)
open Affine.System (cell measurable_cell)

def loss (S : System) : ℝ := 4 * (↑(S.b+1:ℕ):ℝ)

theorem loss_pos (S : System) : 0 < S.loss := by unfold loss; positivity

variable {S : System} {p : Law} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.row_bound (h : S.Stationary p μ) (n m i : ℕ) :
    root (S.rowMass p n i) * (powerSum μ m / (↑(S.b+1:ℕ):ℝ)) ≤
      ∑ j ∈ bins (n+m), root (S.entry p μ n i (n+m) j) := by
  refine mixture_lower (f:=fun w j => S.piece μ w (n+m) j)
    (fun w _ => weight_pos p.pos w) (fun _ _ _ _ => measureReal_nonneg) ?_
  intro w hw
  rw [div_le_iff₀' (by positivity)]
  exact h.piece_bound (mem_filter.mp hw).1 m

theorem Stationary.power_product (h : S.Stationary p μ) (n m : ℕ) :
    powerSum μ n * powerSum μ m ≤ S.loss * powerSum μ (n+m) := by
  have ha := sum_le_sum (s:=bins n) (fun i _ => h.row_bound n m i)
  have hb := ha.trans (h.fine_bound n m)
  rw [← sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
  have hc := mul_le_mul_of_nonneg_right (h.coarse_bound n) (h.powerSum_pos m).le
  unfold loss
  linarith only [hb,hc]

def adjusted (S : System) (μ : Measure ℝ) (n : ℕ) :=
  Real.log S.loss - Real.log (powerSum μ n)

theorem Stationary.subadd (h : S.Stationary p μ) : Subadditive (S.adjusted μ) := by
  intro n m
  have hlog := Real.log_le_log (mul_pos (h.powerSum_pos n) (h.powerSum_pos m))
    (h.power_product n m)
  rw [Real.log_mul (h.powerSum_pos n).ne' (h.powerSum_pos m).ne',
    Real.log_mul S.loss_pos.ne' (h.powerSum_pos _).ne'] at hlog
  unfold adjusted
  linarith only [hlog]

theorem Stationary.bound (h : S.Stationary p μ) :
    BddBelow (Set.range (fun n : ℕ => S.adjusted μ n / n)) := by
  refine ⟨-Real.log 2, ?_⟩
  rintro _ ⟨n,rfl⟩
  change -Real.log 2 ≤ S.adjusted μ n / n
  rcases n.eq_zero_or_pos with hz|hn
  · rw [hz, Nat.cast_zero, div_zero]
    exact neg_nonpos.mpr Affine.log_pos.le
  have hsum : powerSum μ n ≤ S.loss * 2^n := by
    have hstep : powerSum μ n ≤ ∑ _j ∈ bins n, (1:ℝ) := by
      refine sum_le_sum (fun j _ => ?_)
      have hv : root (dyadic μ n j) ≤ root 1 :=
        root_mono measureReal_nonneg measureReal_le_one
      exact hv.trans_eq (Real.one_rpow _)
    rw [sum_const, nsmul_eq_mul, bins, card_range, mul_one] at hstep
    refine hstep.trans ?_
    push_cast
    have hL : 4 ≤ S.loss := by
      rw [loss,Nat.cast_add,Nat.cast_one]
      linarith only [S.b_pos]
    have hx : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hL (zero_le_one.trans hx),hx]
  have hlog := Real.log_le_log (h.powerSum_pos _) hsum
  rw [Real.log_mul S.loss_pos.ne' (by positivity), Real.log_pow] at hlog
  rw [le_div_iff₀ (by positivity), adjusted]
  linarith only [hlog]

end WeightedSpectrum.Four.System
