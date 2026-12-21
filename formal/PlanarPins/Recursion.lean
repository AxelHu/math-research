import PlanarPins.TraceData

/-! The complete annular recursion, with constants independent of the frequency and the pin. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def allowance (t C : ℝ) := momentBudget t C + momentBudget t C*tax (gap t)*2

def costAt (t C : ℝ) : ℕ → ℝ
  | 0 => momentBudget t C
  | n+1 => allowance t C + exp π*costAt t C n

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {P : Packet μ} {t R C : ℝ} (D : Data P t R C)

include D

omit [SFinite μ] in
theorem cost_nonneg (n : ℕ) : 0 ≤ costAt t C n := by
  induction n with
  | zero => exact D.budget
  | succ n ih =>
    have hb := D.budget
    rw [costAt]
    unfold allowance tax
    positivity

theorem one_step {j : ℕ} (hj : j < rank t) :
    P.average j (R^(width t j)) ≤ allowance t C*R^(lastCost t) +
      exp π*P.average (j+1) (R^(width t (j+1))) := by
  have hp := zero_lt_one.trans_le D.base
  have hn := D.budget
  have hm := gauss_tax D.line
  have hh := P.step D.base hm (rpow_pos_of_pos hp (width t j))
    (rpow_pos_of_pos hp (width t (j+1))) (by positivity) (by positivity)
    (D.positive hj.le) (D.all hj.le 0) (D.middle hj)
  apply hh.trans (add_le_add _ le_rfl)
  unfold allowance
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc,←rpow_add hp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
      (mid_length D.line j)) hn
  · have ht : 0 ≤ momentBudget t C*tax (gap t)*2 := by unfold tax;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
      (end_length D.line j)) ht)
    rw [sub_eq_add_neg,rpow_add hp,rpow_add hp]
    exact le_of_eq (by ring)

theorem induction_bound (n j : ℕ) (h : j+n = rank t) :
    P.average j (R^(width t j)) ≤ costAt t C n * R^(lastCost t) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at h
    subst j
    have hp := zero_lt_one.trans_le D.base
    rw [costAt]
    apply (P.basic (rpow_pos_of_pos hp _) (D.all le_rfl 0)).trans
    rw [mul_assoc,←rpow_add hp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
      (by unfold lastCost; linarith only [final_width D.line])) D.budget
  | succ n ih =>
    have h' := ih (j+1) (by omega)
    rw [costAt,add_mul,mul_assoc]
    exact (D.one_step (show j < rank t by omega)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (exp_pos π).le))

theorem gaussian :
    P.average 0 (R^(topScale t)) ≤ costAt t C (rank t)*R^(38*margin t/100) := by
  have hp := zero_lt_one.trans_le D.base
  have ha := P.decrease (j:=0) le_rfl (rpow_pos_of_pos hp _)
    (rpow_le_rpow_of_exponent_le D.base (entry D.line))
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left (D.induction_bound (rank t) 0 (zero_add _))
    (by positivity : 0 ≤ R^(topScale t)/R^(width t 0))).trans
  rw [←rpow_sub hp,mul_left_comm,←rpow_add hp]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.base
    (cost D.line)) (D.cost_nonneg _)

end Data
end Trace

end PlanarPins
