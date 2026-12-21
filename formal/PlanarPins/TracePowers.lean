import PlanarPins.GaussianStep

/-! The spectral estimate uses a summable sequence of singular values, including infinite rank. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

/-- The analytic spectral input: a sequence of singular values with
maximum op and the trace as its even power sum. Zero padding is allowed. -/
structure Spectrum (k : ℕ) (q op H : ℝ) where
  value : ℕ → ℝ
  nn : ∀ i, 0 ≤ value i
  top : value 0 = op
  bound : ∀ i, value i ≤ op
  hs : ℝ
  hs_le : hs ≤ H
  square : HasSum (fun i => value i^2) hs
  moment : HasSum (fun i => value i^(2*k)) q

namespace Spectrum

variable {k : ℕ} {q op H : ℝ} (S : Spectrum k q op H)
include S

theorem nonneg : 0 ≤ op := (S.nn 0).trans_eq S.top

theorem positive : 0 ≤ q :=
  HasSum.nonneg (fun i => pow_nonneg (S.nn i) _) S.moment

theorem lower : op^(2*k) ≤ q := by
  rw [←S.top]
  exact le_hasSum S.moment 0 (fun j _ => pow_nonneg (S.nn j) _)

theorem upper (hk : 1 ≤ k) : q ≤ op^(2*k-2)*H := by
  apply le_trans _ (mul_le_mul_of_nonneg_left S.hs_le (pow_nonneg S.nonneg (2*k-2)))
  apply hasSum_le _ S.moment (S.square.mul_left _)
  intro i
  have h : 2*k = (2*k-2)+2 := by omega
  calc
    _ = S.value i^(2*k-2)*S.value i^2 := by rw [←pow_add,←h]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.nn i) (S.bound i) _) (sq_nonneg _)

theorem extract (hk : 1 ≤ k) {R z : ℝ} (hr : 1 ≤ R)
    (hq : q ≤ R^(-(2*(k:ℝ))*z)) : op ≤ R^(-z) := by
  have h : op^(2*k) ≤ (R^(-z))^(2*k) := by
    rw [←rpow_mul_natCast (zero_le_one.trans hr)]
    push_cast
    rw [show -z*(2*(k:ℝ))= -(2*(k:ℝ))*z by ring]
    exact S.lower.trans hq
  by_contra! he
  exact h.not_gt (pow_lt_pow_left₀ he
    (rpow_pos_of_pos (zero_lt_one.trans_le hr) _).le (by omega))

end Spectrum

def momentBudget (t C : ℝ) := C^(2*momentOrder t-2)*C
def growth (t : ℝ) := margin t/1000

theorem order_pos (t : ℝ) : 1 ≤ momentOrder t := by unfold momentOrder; omega

theorem moment_power {t C R op q : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (S : Spectrum (momentOrder t) q op (C*R^(growth t))) (e : ℝ)
    (h : op ≤ C*R^e) :
    q ≤ momentBudget t C * R^((2*(momentOrder t:ℝ)-2)*e+growth t) := by
  have hp := zero_lt_one.trans_le hr
  have hk := order_pos t
  apply (S.upper hk).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S.nonneg h (2*momentOrder t-2))
    (show 0 ≤ C*R^(growth t) by positivity)).trans_eq
  rw [mul_pow,←rpow_mul_natCast hp.le,Nat.cast_sub (by omega : 2 ≤ 2*momentOrder t),
    Nat.cast_mul,Nat.cast_ofNat,mul_comm e, rpow_add hp]
  unfold momentBudget
  ring

end Trace

end PlanarPins
