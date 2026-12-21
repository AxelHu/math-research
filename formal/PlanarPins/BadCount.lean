import PlanarPins.BadInterval

/-! Counting every exceptional unit interval across both signs of the annulus. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def countCost (t C H K : ℝ) := 4*costAt t C (rank t)*widthCost t C H/price K

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Packet μ} {t R C H K : ℝ}

theorem count_exponent (l : Line t) :
    38*margin t/100-radPower t-threshold t ≤ 3*margin t/5 := by
  unfold radPower growth threshold
  linarith only [l.trace_cost,l.m]

namespace Data

variable (D : Data P t R C)
include D

theorem cost_pos (H K : ℝ) : 0 ≤ countCost t C H K :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (D.cost_nonneg _))
    (zero_le_one.trans (D.denominator H))) (exp_pos _).le

theorem available [SFinite μ] (H K : ℝ) :
    4*P.average 0 (R^(topScale t)) /
      (radius t R C H*(price K*R^(threshold t))) ≤ countCost t C H K*R^(3*margin t/5) := by
  have hp := zero_lt_one.trans_le D.base
  have hw : 0 < price K := exp_pos _
  have hh' := (D.radius_bounds H).1
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left D.gaussian (by norm_num : (0:ℝ) ≤ 4))
    (mul_nonneg hh'.le (mul_nonneg hw.le (rpow_pos_of_pos hp (threshold t)).le))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
    (count_exponent D.line)) (D.cost_pos H K))
  rw [rpow_sub hp,rpow_sub hp]
  unfold countCost radius
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring)

theorem count [SFinite μ] (h : ∀ z, |2*π*P.phase z| ≤ H)
    (s : Finset ℤ) (hs : ∀ i ∈ s, Bad P t R K i) :
    (s.card:ℝ) ≤ countCost t C H K*R^(3*margin t/5) := by
  have hi : Integrable (charged P (R^(topScale t))) volume :=
    P.signal_int 0 (zero_lt_one.trans_le D.scale)
  have hh := (sum_le_sum (s:=s) (fun i he => D.fee h (hs i he))).trans
    (overlap hi D.charge_nn s)
  rw [sum_const,nsmul_eq_mul] at hh
  apply le_trans _ (D.available H K)
  exact (le_div_iff₀ (mul_pos (D.radius_bounds H).1
    (mul_pos (exp_pos _) (rpow_pos_of_pos (zero_lt_one.trans_le D.base) _)))).mpr hh

theorem selection [SFinite μ] (h : ∀ z, |2*π*P.phase z| ≤ H)
    {I : Type*} [Fintype I] (index : I → ℤ) (inj : Function.Injective index) (K : ℝ) :
    ∃ s : Finset I, (s.card:ℝ) ≤ countCost t C H K*R^(3*margin t/5) ∧
      ∀ i ∉ s, ∀ r ∈ Set.Icc (index i:ℝ) (index i+1), |r| ≤ K*R^(topScale t) →
        D.op 0 r ≤ R^(-xi t) := by
  let s := univ.filter (fun i => Bad P t R K (index i))
  have hs : ∀ i ∈ s.image index, Bad P t R K i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hh := D.count h _ hs
  rw [card_image_of_injective _ inj] at hh
  refine ⟨s,hh,?_⟩
  intro i hi r hr hk
  apply (D.spectrum 0 (Nat.zero_le _) r).extract (order_pos t) D.base
  exact le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ i,r,hr,hk,ht⟩)

end Data
end Trace

end PlanarPins
