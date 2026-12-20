import TwoStrips.Growth
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Incompatibility of two long strips

All constants and endpoints here are explicit. The cost input is
w² ≤ 64 t A and the denominator input is D ≤ 4 b² with t = log (2b).
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

theorem scale_ge_one {a : ℕ} (ha : 2 ≤ a) : 1 ≤ scale a := by
  unfold scale
  split
  · exact le_rfl
  · have h : (3 : ℝ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans h)

theorem weight_ge_degree {a : ℕ} {p : ℤ[X]} (hp : p.IsPrimitive) :
    p.natDegree * scale a ≤ weight a p :=
  le_add_of_nonneg_right (Real.log_nonneg (mahler_ge_one hp))

theorem log_hadamard_loss {N r t : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hN : 0 < N) (hrs : r^2 ≤ 64*t) (hNu : N ≤ 11000000*t) :
    r/2 * log N ≤ 40000*t := by
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN)
  rw [Real.log_sqrt hN.le] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hr
  have hs := sq_nonneg (1000*r - Real.sqrt N)
  nlinarith [Real.sq_sqrt hN.le]

def windowLength (t w : ℝ) : ℕ := ⌈10000000*t/w⌉₊

/-- Ceilings are taken on the full sequence length, before subtracting
two copies of the recurrence degree. -/
theorem window_geometry {r : ℕ} {t w A : ℝ} (hr : 0 < r)
    (hA : 1 ≤ A) (ht : A ≤ t) (hrw : (r : ℝ)*A ≤ w)
    (hw : w^2 ≤ 64*t*A) :
    r+r ≤ windowLength t w ∧
      ∀ k : ℕ, windowLength t w + 1 = r+r+k →
        9000000*t ≤ k*w ∧ (r : ℝ)/2 * log (r+k : ℕ) ≤ 40000*t := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA0 : 0 < A := by linarith
  have ht0 : 0 < t := by linarith
  have hrle : (r : ℝ) ≤ w := (le_mul_of_one_le_right (by positivity) hA).trans hrw
  have hw1 : 1 ≤ w := hr1.trans hrle
  have hw0 : 0 < w := by linarith
  have hrwu : (r : ℝ)*w ≤ 64*t := by
    apply le_of_mul_le_mul_right _ hA0
    nlinarith [mul_le_mul_of_nonneg_right hrw hw0.le]
  have hr2 : (r : ℝ)^2 ≤ 64*t := by
    nlinarith [mul_le_mul_of_nonneg_left hrle (Nat.cast_nonneg (α := ℝ) r)]
  have hL : 10000000*t ≤ (windowLength t w : ℝ)*w :=
    (div_le_iff₀ hw0).mp (Nat.le_ceil _)
  have hLu : (windowLength t w : ℝ) < 10000000*t + 1 := by
    have hquot := div_le_self (by positivity : 0 ≤ 10000000*t) hw1
    exact lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith)
  constructor
  · have h : (r : ℝ) + r ≤ windowLength t w := by
      apply le_of_mul_le_mul_right _ hw0
      linarith
    exact_mod_cast h
  · intro k hk
    have heq : (windowLength t w : ℝ)+1 = (r : ℝ)+r+k := by exact_mod_cast hk
    constructor
    · linarith [congrArg (· * w) heq]
    · apply log_hadamard_loss ht0 (by positivity) (by positivity) hr2
      push_cast
      linarith

/-- The finite data required on a single axis. The recurrence and the
geometric progression modulo one are both checked on their actual domains. -/
def Axis (r k D : ℕ) (p : ℤ[X]) : Prop :=
  ∃ (x : ℕ → ℝ) (m : ℤ), GeometricModOne (r+r+k-1) x m ∧
    (∃ n : ℤ, (D : ℝ) * x 0 = n) ∧
    (∀ i < r+r+k-1, |x i| ≤ 1) ∧
    Recurs r k x p.coeff ∧ (headBlock r x).det ≠ 0

variable {r k a D b : ℕ} {p q : ℤ[X]}

theorem Axis.log_bound (h : Axis r k D p) (hr : 0 < r)
    (hD : 0 < D) (hp : p.IsPrimitive) (hdeg : p.natDegree ≤ r) :
    (k : ℝ) * log (complexPoly p).mahlerMeasure ≤
      log D + (r : ℝ)/2 * log (r+k : ℕ) := by
  obtain ⟨x, m, hx, hd, hb, hrec, hhead⟩ := h
  exact finite_log_bound hr hD hx hd hb hp hdeg hrec hhead

/-- The common denominator controls the joint degree-height cost. -/
theorem two_axis_log_bound (ha : 2 ≤ a) (hr : 0 < r) (hD : 0 < D)
    (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdeg : p.natDegree = r) (hrel : Related a p q)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0)
    (h₁ : Axis r k D p) (h₂ : Axis r k D q) :
    (k : ℝ) * weight a p ≤ 26 * (log D + (r : ℝ)/2 * log (r+k : ℕ)) := by
  have hqdeg := (related_degree (by omega) hp hrel).trans hdeg
  have h := mul_le_mul_of_nonneg_left (joint_growth ha hp hq hrel hzero hone)
    (Nat.cast_nonneg (α := ℝ) k)
  have h₁' := h₁.log_bound hr hD hp hdeg.le
  have h₂' := h₂.log_bound hr hD hq hqdeg.le
  rcases max_choice (log (complexPoly p).mahlerMeasure)
    (log (complexPoly q).mahlerMeasure) with hmax | hmax <;> rw [hmax] at h <;> linarith

theorem no_long_pair (ha : 2 ≤ a) (hr : 0 < r) (hD : 0 < D)
    (hDb : D ≤ 4*b^2) (ht : scale a ≤ log (2*(b : ℝ)))
    (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hdeg : p.natDegree = r) (hrel : Related a p q)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0)
    (hcost : weight a p ^ 2 ≤ 64*log (2*(b : ℝ))*scale a)
    (hk : windowLength (log (2*(b : ℝ))) (weight a p) + 1 = r+r+k)
    (h₁ : Axis r k D p) (h₂ : Axis r k D q) : False := by
  have hA := scale_ge_one ha
  have h := two_axis_log_bound ha hr hD hp hq hdeg hrel hzero hone h₁ h₂
  have hrw := weight_ge_degree (a := a) hp
  rw [hdeg] at hrw
  obtain ⟨hlo, hup⟩ := (window_geometry hr hA ht hrw hcost).2 k hk
  have hd : (D : ℝ) ≤ (2*(b : ℝ))^2 := by
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    exact_mod_cast hDb
  have hd' := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hd'
  push_cast at hd'
  linarith

end
end TwoStrips
