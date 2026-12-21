import PlanarPins.Neighbors

/-! A single bad interval is paid for by trace mass, without choosing a maximizing point. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def price (K : ℝ) := exp (-π*(K+1)^2)

theorem price_le {K L r x : ℝ} (hL : 1 ≤ L) (hr : |r| ≤ K*L) (hx : |x| ≤ 1) :
    price K ≤ gauss L (r+x) := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have h : |(r+x)/L| ≤ K+1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hr,hx,hL,abs_add_le r x]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr pi_pos.le))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Packet μ}
    {t R C K H : ℝ}

def charged (P : Packet μ) (L r : ℝ) := P.signal 0 r*gauss L r

def Bad (P : Packet μ) (t R K : ℝ) (i : ℤ) :=
  ∃ r ∈ Set.Icc (i:ℝ) (i+1), |r| ≤ K*R^(topScale t) ∧ R^(threshold t) < P.signal 0 r

namespace Data

variable (D : Data P t R C)
include D

theorem scale : 1 ≤ R^(topScale t) :=
  one_le_rpow D.base (by unfold topScale; linarith only [D.line.b,D.line.x])

theorem charge_nn (r : ℝ) : 0 ≤ charged P (R^(topScale t)) r :=
  mul_nonneg (D.positive (Nat.zero_le _) r) (gauss_pos _ _).le

theorem paid {r : ℝ} (h : ∀ z, |2*π*P.phase z| ≤ H)
    (hr : |r| ≤ K*R^(topScale t)) (hit : R^(threshold t) < P.signal 0 r)
    (x : ℝ) (hx : |x| ≤ radius t R C H) :
    price K * R^(threshold t) ≤
      charged P (R^(topScale t)) (r+x)+charged P (R^(topScale t)) (r-x) := by
  have hb : R^(threshold t) ≤ P.signal 0 (r+x)+P.signal 0 (r-x) := by
    linarith only [P.curvature h 0 r x,D.loss_budget H hx,hit]
  have hw := hx.trans (D.radius_bounds H).2
  have hh : price K ≤ gauss (R^(topScale t)) (r-x) := by
    rw [sub_eq_add_neg]
    exact price_le D.scale hr (by rw [abs_neg];exact hw)
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ price K from (exp_pos _).le)).trans
  rw [mul_add,mul_comm (price K),mul_comm (price K)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (price_le D.scale hr hw) (D.positive (Nat.zero_le _) _))
    (mul_le_mul_of_nonneg_left hh (D.positive (Nat.zero_le _) _))

theorem fee {i : ℤ} (h : ∀ z, |2*π*P.phase z| ≤ H) (hit : Bad P t R K i) :
    radius t R C H*(price K*R^(threshold t)) ≤
      ∫ r in triple i, charged P (R^(topScale t)) r := by
  obtain ⟨r,hi,hr,ht⟩ := hit
  have hc : Continuous (charged P (R^(topScale t))) := by
    exact (P.continuous 0).mul (by unfold gauss;fun_prop)
  exact pay_interval hc (P.signal_int 0 (zero_lt_one.trans_le D.scale)) D.charge_nn hi
    (D.radius_bounds H).1.le (D.radius_bounds H).2 (D.paid h hr ht)

end Data
end Trace

end PlanarPins
