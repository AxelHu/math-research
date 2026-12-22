import EntropySubgroups.Defs

/-!
# Finite entropy and comparisons of masses

Labels may repeat a value of the signal. Summing by the original labels
lets us compare with any other finite law without a finiteness hypothesis
on the common range. A reference law need not be normalized in the
log-ratio estimate.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {Ω Ξ A B : Type*} [Fintype Ω] [Fintype Ξ]

namespace Information

open Classical in
/-- Mass at an arbitrary value, including values outside the support. -/
def pointMass (w : Ω → ℝ) (X : Ω → A) (a : A) : ℝ :=
  ∑ i, if X i = a then w i else 0

theorem pointMass_self (w : Ω → ℝ) (X : Ω → A) (i : Ω) :
    pointMass w X (X i) = discreteAtom w X i := rfl

theorem pointMass_nonneg (w : Ω → ℝ) (X : Ω → A) (hw : ∀ i, 0 ≤ w i) (a : A) :
    0 ≤ pointMass w X a := by
  classical
  exact sum_nonneg fun i _ => by split <;> simp [hw i]

theorem pointMass_tilt (w : Ω → ℝ) (X : Ω → A) (q : A → ℝ) (a : A) :
    pointMass (fun i => w i * q (X i)) X a = pointMass w X a * q a := by
  classical
  unfold pointMass
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp_all only [zero_mul]

/-- Each occupied fibre contributes exactly one copy of its reference
mass. An unoccupied fibre contributes zero. -/
theorem mass_ratio_sum_le (w : Ω → ℝ) (X : Ω → A) (v : Ξ → ℝ) (V : Ξ → A)
    (hv : ∀ j, 0 ≤ v j) :
    (∑ i, w i * (pointMass v V (X i) / discreteAtom w X i)) ≤ ∑ j, v j := by
  classical
  calc
    _ = ∑ i, ∑ j, w i * ((if V j = X i then v j else 0) / pointMass w X (X i)) := by
      simp only [pointMass, discreteAtom, sum_div, mul_sum]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      let b := pointMass w X (V j)
      calc
        _ = b / b * v j := by
          change _ = (∑ i, if X i = V j then w i else 0) / b * v j
          rw [sum_div, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : X i = V j
          · rw [if_pos hi.symm, if_pos hi, hi]
            change w i * (v j / b) = w i / b * v j
            ring
          · simp only [if_neg hi, if_neg (Ne.symm hi), zero_div, zero_mul, mul_zero]
        _ ≤ v j := mul_le_of_le_one_left (hv j) (div_self_le_one b)

/-- A version of Gibbs' inequality with the reference mass left explicit. -/
theorem log_ratio_le (w : Ω → ℝ) (X : Ω → A) (v : Ξ → ℝ) (V : Ξ → A)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i, 0 < pointMass v V (X i)) (hx : ∀ i, 0 < discreteAtom w X i) :
    (∑ i, w i * log (pointMass v V (X i) / discreteAtom w X i)) ≤ (∑ j, v j) - 1 := by
  calc
    _ ≤ ∑ i, w i * (pointMass v V (X i) / discreteAtom w X i - 1) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (hp i) (hx i))) (hw i).le
    _ ≤ _ := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hs]
      exact sub_le_sub (mass_ratio_sum_le w X v V hv) le_rfl

end Information

open Information

theorem discreteAtom_pos (w : Ω → ℝ) (X : Ω → A) (hw : ∀ i, 0 < w i) (i : Ω) :
    0 < discreteAtom w X i := by
  classical
  unfold discreteAtom
  exact sum_pos' (fun j _ => by split <;> simp [(hw j).le])
    ⟨i, mem_univ i, by simp [hw i]⟩

theorem discreteAtom_le_one (w : Ω → ℝ) (X : Ω → A) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (i : Ω) : discreteAtom w X i ≤ 1 := by
  classical
  unfold discreteAtom
  exact (sum_le_sum (fun j _ => by split <;> simp [(hw j).le])).trans hs.le

theorem discreteEntropy_nonneg (w : Ω → ℝ) (X : Ω → A) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) : 0 ≤ discreteEntropy w X :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le
    (neg_nonneg.mpr (log_nonpos (discreteAtom_pos w X hw i).le (discreteAtom_le_one w X hw hs i)))

theorem discreteEntropy_le_of_fibres (w : Ω → ℝ) (Y : Ω → A) (Z : Ω → B)
    (hw : ∀ i, 0 < w i) (h : ∀ a b, Z a = Z b → Y a = Y b) :
    discreteEntropy w Y ≤ discreteEntropy w Z := by
  classical
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neg_le_neg
    (log_le_log (discreteAtom_pos w Z hw i) ?_)) (hw i).le
  unfold discreteAtom
  refine sum_le_sum fun j _ => ?_
  by_cases he : Z j = Z i
  · rw [if_pos he, if_pos (h j i he)]
  · rw [if_neg he]
    split <;> simp [(hw j).le]

theorem discreteEntropy_eq_of_fibres (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B)
    (h : ∀ a b, X a = X b ↔ Y a = Y b) : discreteEntropy w X = discreteEntropy w Y := by
  classical
  simp only [discreteEntropy, discreteAtom, h]

theorem discreteEntropy_le_cross (w : Ω → ℝ) (X : Ω → A) (v : Ξ → ℝ) (V : Ξ → A)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1)
    (hp : ∀ i, 0 < pointMass v V (X i)) :
    discreteEntropy w X ≤ ∑ i, w i * (-log (pointMass v V (X i))) := by
  have h := log_ratio_le w X v V hw hs hv hp (discreteAtom_pos w X hw)
  simp only [log_div (hp _).ne' (discreteAtom_pos w X hw _).ne', mul_sub, sum_sub_distrib,
    ht, sub_self] at h
  simp only [discreteEntropy, mul_neg, sum_neg_distrib]
  linarith only [h]

theorem discreteEntropy_joint_le (w : Ω → ℝ) (X : Ω → A) (Y : Ω → B)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    discreteEntropy w (fun i => (X i, Y i)) ≤ discreteEntropy w X + discreteEntropy w Y := by
  classical
  let v := fun a : Ω × Ω => w a.1 * w a.2
  let V := fun a : Ω × Ω => (X a.1, Y a.2)
  have hv : ∀ a, 0 ≤ v a := fun a => (mul_pos (hw a.1) (hw a.2)).le
  have ht : ∑ a, v a = 1 := by
    simp only [v, Fintype.sum_prod_type, ← mul_sum, hs, mul_one]
  have he (i : Ω) : pointMass v V (X i, Y i) = discreteAtom w X i * discreteAtom w Y i := by
    unfold pointMass discreteAtom
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : X a = X i <;> by_cases h2 : Y b = Y i <;> simp [V, v, h1, h2]
  have hp (i : Ω) : 0 < pointMass v V (X i, Y i) := by
    rw [he]
    exact mul_pos (discreteAtom_pos w X hw i) (discreteAtom_pos w Y hw i)
  refine (discreteEntropy_le_cross w (fun i => (X i, Y i)) v V hw hs hv ht hp).trans_eq ?_
  unfold discreteEntropy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [he, log_mul (discreteAtom_pos w X hw i).ne' (discreteAtom_pos w Y hw i).ne']
  ring

end EntropySubgroups
