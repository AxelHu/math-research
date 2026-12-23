import CutOverlaps.DifferenceTube
import CutOverlaps.HistoryJetDyadic

/-! Taylor coefficients from repeated divided differences.
The Schwarz bound leaves the radius unchanged. This will be used
both for a very small report disk and for a fixed analytic disk. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}


structure Bound (f : ℂ → ℂ) (a : ℂ) (R M : ℝ) : Prop where
  positive : 0 < R
  smooth : DifferentiableOn ℂ f (ball a R)
  bound : ∀ z ∈ ball a R, ‖f z‖ ≤ M

namespace Bound

theorem center (h : Bound f a R M) : ‖f a‖ ≤ M := h.bound a (mem_ball_self h.positive)

theorem nn (h : Bound f a R M) : 0 ≤ M := (norm_nonneg _).trans h.center

theorem derivative (h : Bound f a R M) : Bound (dslope f a) a R (2*M/R) := by
  have near := isOpen_ball.mem_nhds (mem_ball_self h.positive : a ∈ ball a R)
  refine ⟨h.positive,(Complex.differentiableOn_dslope near).mpr h.smooth,?_⟩
  intro y hy
  refine Complex.norm_dslope_le_div_of_mapsTo_ball h.smooth ?_ hy
  intro z hz
  apply mem_closedBall.mpr
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound z hz) h.center)

end Bound

def drop (a : ℂ) (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | k+1 => dslope (drop a f k) a

def coeff (a : ℂ) (f : ℂ → ℂ) (k : ℕ) := drop a f k a

theorem Bound.drop_bound (h : Bound f a R M) (k : ℕ) :
    Bound (drop a f k) a R ((2/R)^k*M) := by
  induction k with
  | zero => simpa only [drop,pow_zero,one_mul] using h
  | succ k ih =>
    rw [drop,pow_succ',show 2/R * (2/R)^k*M = 2*((2/R)^k*M)/R by ring]
    exact ih.derivative

theorem Bound.coeff_le (h : Bound f a R M) (k : ℕ) :
    ‖coeff a f k‖ ≤ (2/R)^k*M := (h.drop_bound k).center

theorem expansion (f : ℂ → ℂ) (a z : ℂ) (n : ℕ) :
    f z = (∑ j ∈ Finset.range n, coeff a f j*(z-a)^j) + drop a f n z*(z-a)^n := by
  induction n with
  | zero => simp [drop]
  | succ n ih =>
    have step : drop a f n z = coeff a f n + (z-a)*drop a f (n+1) z := by
      rw [show (z-a)*drop a f (n+1) z = drop a f n z - drop a f n a from
        sub_smul_dslope (drop a f n) a z]
      unfold coeff
      ring
    rw [Finset.sum_range_succ,pow_succ]
    exact ih.trans (by rw [step]; ring)

theorem Bound.remainder (h : Bound f a R M) (n : ℕ) (hz : z ∈ ball a R) :
    ‖f z - ∑ j ∈ Finset.range n, coeff a f j*(z-a)^j‖ ≤
      (2/R*dist z a)^n*M := by
  rw [sub_eq_iff_eq_add.mpr ((expansion f a z n).trans (add_comm _ _)),norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right ((h.drop_bound n).bound z hz) (pow_nonneg (norm_nonneg _) n)).trans_eq ?_
  rw [dist_eq_norm,mul_pow]
  ring


end CutOverlaps.History.Disks
