module

public import NormWires.Budget

@[expose] public section

/-!
# Correction by additive one-Lipschitz probes

Only the displayed Lipschitz estimates are used. No symmetry, triangle
inequality or separation property is needed for the cost function.
A separate charge for each calibrated slope allows smaller budgets
when most of the slopes vanish or are small.
-/

noncomputable section

namespace NormWires

open Finset

variable {M : Type*} [CommMonoid M] {I : Type*} [DecidableEq I] [Fintype I]
    {d : M → M → ℝ} {f : M → ℝ} {h : Finset I → M → ℝ}

/-- An additive real witness on the multiplicative monoid, of cost at most one. -/
structure Admissible (d : M → M → ℝ) (f : M → ℝ) : Prop where
  mul (u v : M) : f (u * v) = f u + f v
  lip (u v : M) : |f u - f v| ≤ d u v

theorem Admissible.nonneg (hf : Admissible d f) (u v : M) : 0 ≤ d u v :=
  (abs_nonneg _).trans (hf.lip u v)

/-- The linear functional which selects one label support. -/
def coordinate (h : Finset I → M → ℝ) (S : Finset I) (u : M) : ℝ :=
  -(∑ B ∈ probes S, sign S B * h B u)

theorem coordinate_mul (hh : ∀ B, Admissible d (h B)) (S : Finset I) (u v : M) :
    coordinate h S (u * v) = coordinate h S u + coordinate h S v := by
  simp only [coordinate,fun B => (hh B).mul u v,mul_add,sum_add_distrib,neg_add]

theorem coordinate_lip (hh : ∀ B, Admissible d (h B)) (S : Finset I) (u v : M) :
    |coordinate h S u - coordinate h S v| ≤ ((probes S).card : ℝ) * d u v := by
  unfold coordinate
  rw [neg_sub_neg,abs_sub_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ _B ∈ probes S, d u v) = ((probes S).card : ℝ) * d u v := by
    rw [sum_const,nsmul_eq_mul]
  rw [← he]
  refine sum_le_sum fun B _ => ?_
  rw [← mul_sub,abs_mul,abs_sign,one_mul]
  exact (hh B).lip u v

omit [CommMonoid M] in
/-- The unit response and all scalar multiples are handled together. -/
theorem coordinate_response {S T : Finset I} (hs : S ∈ supports I) (ht : 2 ≤ T.card)
    {u : M} {w : ℝ} (hu : ∀ B, h B u = w * response B T) :
    coordinate h S u = w * (if S = T then 1 else 0) := by
  have hp := mem_supports.mp hs
  have hn := card_pos.mp (show 0 < S.card by omega)
  rw [coordinate,← inverse S T hn ht,mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun B _ => ?_
  rw [hu,mul_left_comm]

/-- Remove the coordinates with the specified slopes. -/
def corrected (f : M → ℝ) (h : Finset I → M → ℝ) (a : Finset I → ℝ) (u : M) : ℝ :=
  f u - ∑ S ∈ supports I, a S * coordinate h S u

/-- Cost bound retaining the absolute values of the individual slopes. -/
def charge (a : Finset I → ℝ) : ℝ :=
  1 + ∑ S ∈ supports I, |a S| * ((probes S).card : ℝ)

theorem charge_pos (a : Finset I → ℝ) : 0 < charge a := by
  unfold charge
  positivity

theorem charge_le {a : Finset I → ℝ} (hm : 2 ≤ Fintype.card I)
    (ha : ∀ S, 2 ≤ S.card → |a S| ≤ 1) : charge a ≤ budget (Fintype.card I) := by
  rw [charge,budget_eq hm]
  refine add_le_add_right (sum_le_sum fun S hs => ?_) _
  exact mul_le_of_le_one_left (by positivity) (ha S (mem_supports.mp hs))

variable (a : Finset I → ℝ)

theorem corrected_mul (hf : Admissible d f) (hh : ∀ B, Admissible d (h B)) (u v : M) :
    corrected f h a (u * v) = corrected f h a u + corrected f h a v := by
  simp only [corrected,hf.mul,coordinate_mul hh,mul_add,sum_add_distrib]
  ring

theorem corrected_lip (hf : Admissible d f) (hh : ∀ B, Admissible d (h B)) (u v : M) :
    |corrected f h a u - corrected f h a v| ≤ charge a * d u v := by
  unfold corrected charge
  rw [sub_sub_sub_comm,← sum_sub_distrib,add_mul,one_mul,sum_mul]
  refine (abs_sub _ _).trans (add_le_add (hf.lip u v) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coordinate_lip hh S u v) (abs_nonneg _)

omit [CommMonoid M] in
theorem corrected_gap {X Y : M} (he : ∀ B, h B X = h B Y) :
    corrected f h a Y - corrected f h a X = f Y - f X := by
  simp only [corrected,coordinate,he,sub_sub_sub_cancel_right]

omit [CommMonoid M] in
theorem corrected_zero {T : Finset I} (ht : 2 ≤ T.card) {u : M} {w : ℝ}
    (hf : f u = w * a T) (hh : ∀ B, h B u = w * response B T) :
    corrected f h a u = 0 := by
  rw [corrected,hf,sum_eq_single_of_mem T (mem_supports.mpr ht)]
  · rw [coordinate_response (mem_supports.mpr ht) ht hh,ite_eq_left rfl,mul_one,mul_comm,sub_self]
  intro S hs hn
  rw [coordinate_response hs ht hh,ite_eq_right hn,mul_zero,mul_zero]

end NormWires
