import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete Stieltjes transforms. Poles index the squares of the
positive frequencies. We use a real variable for the gap estimates. -/

noncomputable section
namespace BooleanMixing

open Filter Set Topology

structure Spectrum where
  pole : ℕ → ℝ
  weight : ℕ → ℝ
  pos : ∀ i, 0 < pole i
  ordered : StrictMono pole
  unbounded : Tendsto pole atTop atTop
  positive : ∀ i, 0 < weight i
  mass : HasSum weight 1

namespace Spectrum

variable (S : Spectrum)

def term (i : ℕ) (x : ℝ) : ℝ :=
  S.weight i * S.pole i / (S.pole i - x)

def series (x : ℝ) : ℝ := ∑' i, S.term i x

def cterm (i : ℕ) (w : ℂ) : ℂ :=
  ↑(S.weight i * S.pole i) / ((S.pole i : ℂ) - w)

def complexSeries (w : ℂ) : ℂ := ∑' i, S.cterm i w

def gap (n : ℕ) : Set ℝ := Ioo (S.pole n) (S.pole (n+1))

theorem location {i n : ℕ} {x : ℝ} (hx : x ∈ S.gap n) :
    S.pole i < x ∨ x < S.pole i := by
  rcases le_or_gt i n with h | h
  · exact Or.inl ((S.ordered.monotone h).trans_lt hx.1)
  · exact Or.inr (hx.2.trans_le (S.ordered.monotone h))

theorem apart {i n : ℕ} {x : ℝ} (hx : x ∈ S.gap n) :
    S.pole i - x ≠ 0 :=
  sub_ne_zero.mpr ((S.location (i := i) hx).elim ne_of_lt ne_of_gt)

theorem real_axis (x : ℝ) : S.complexSeries x = ↑(S.series x) := by
  simp [complexSeries, series, Complex.ofReal_tsum, term, cterm]

theorem complex_summable (w : ℂ) : Summable (fun i => S.cterm i w) := by
  apply Summable.of_norm_bounded_eventually (S.mass.summable.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [S.unbounded.eventually (eventually_ge_atTop (2 * ‖w‖))] with i hi
  have hp := S.pos i
  have hw := S.positive i
  have hb := norm_sub_norm_le (S.pole i : ℂ) w
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hb
  have hd : S.pole i ≤ 2 * ‖(S.pole i : ℂ) - w‖ := by linarith
  have hu : 0 < ‖(S.pole i : ℂ) - w‖ := by linarith
  rw [cterm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hw hp)]
  apply (div_le_iff₀ hu).mpr
  linarith only [mul_le_mul_of_nonneg_left hd hw.le]

theorem real_summable (x : ℝ) : Summable (fun i => S.term i x) := by
  apply Complex.summable_ofReal.mp
  simpa only [cterm, term, Complex.ofReal_div, Complex.ofReal_sub] using S.complex_summable x

theorem below {x : ℝ} (hx : x < S.pole 0) : 0 < S.series x := by
  have hp (i : ℕ) : 0 < S.term i x :=
    div_pos (mul_pos (S.positive i) (S.pos i))
      (sub_pos.mpr (hx.trans_le (S.ordered.monotone (Nat.zero_le i))))
  exact (S.real_summable x).tsum_pos (fun i => (hp i).le) 0 (hp 0)

/-- The signed imaginary part is a strictly positive sum away from the real axis. -/
theorem imaginary {w : ℂ} (hw : w.im ≠ 0) :
    0 < w.im * (S.complexSeries w).im := by
  have hpos (i : ℕ) : 0 < w.im * (S.cterm i w).im := by
    have hn : (S.pole i : ℂ) - w ≠ 0 := by
      intro h
      have he := congrArg Complex.im h
      simp [hw] at he
    have hd := Complex.normSq_pos.mpr hn
    have eq : w.im * (S.cterm i w).im =
        S.weight i * S.pole i * w.im^2 / Complex.normSq ((S.pole i : ℂ) - w) := by
      simp only [cterm, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
      ring
    rw [eq]
    exact div_pos (mul_pos (mul_pos (S.positive i) (S.pos i)) (sq_pos_of_ne_zero hw)) hd
  have hsum := (Complex.hasSum_im (S.complex_summable w).hasSum).mul_left w.im
  rw [complexSeries, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun i => (hpos i).le) 0 (hpos 0)

theorem only_real {w : ℂ} (h : S.complexSeries w = 0) : w.im = 0 := by
  by_contra hw
  have hpos := S.imaginary hw
  simp [h] at hpos

end Spectrum
end BooleanMixing
