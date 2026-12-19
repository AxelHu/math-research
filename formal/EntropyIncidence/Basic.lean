import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Increasing coordinate for the power sum. At q = 1 the coordinate is the identity. -/
def encode (q t : ℝ) : ℝ :=
  if q = 1 then t else exp ((1-q)*t)/(1-q)

def charge (q x : ℝ) : ℝ := x * encode q (-log x)

def powerSum (q : ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, p i * exp ((1-q)*(-log (p i)))

def shannon (p : ι → ℝ) : ℝ := ∑ i, p i * (-log (p i))

/-- Finite orders. The mass multiplier suppresses zero entries even when q = 0. -/
def renyi (q : ℝ) (p : ι → ℝ) : ℝ :=
  if q = 1 then shannon p else log (powerSum q p)/(1-q)

theorem encode_strict (q : ℝ) : StrictMono (encode q) := by
  intro x y h
  unfold encode
  split
  · exact h
  next hq =>
    rcases lt_or_gt_of_ne hq with hq|hq
    · have hh := sub_pos.mpr hq
      exact div_lt_div_of_pos_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hh)) hh
    · have hh := sub_neg.mpr hq
      exact div_lt_div_of_neg_of_lt hh (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h hh))

theorem shift (q x y : ℝ) :
    encode q (x+y) = exp ((1-q)*y) * encode q x + (if q = 1 then y else 0) := by
  by_cases h : q = 1
  · simp [h, encode]
  simp only [encode, if_neg h, mul_add, exp_add]
  ring

@[simp] theorem charge_zero (q : ℝ) : charge q 0 = 0 := by
  simp [charge]

structure Law (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

variable {p : ι → ℝ}

theorem Law.exists_pos (hp : Law p) : ∃ i, 0 < p i := by
  by_contra! h
  have he := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [hp.sum] at he
  norm_num at he

theorem Law.powerSum_pos (hp : Law p) (q : ℝ) : 0 < powerSum q p := by
  obtain ⟨i, hi⟩ := hp.exists_pos
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hp.nonneg x) (exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (exp_pos _)⟩

theorem Law.encode_renyi (hp : Law p) (q : ℝ) :
    encode q (renyi q p) = ∑ i, charge q (p i) := by
  by_cases h : q = 1
  · simp only [encode, renyi, if_pos h, shannon, charge]
  simp only [encode, renyi, if_neg h, charge, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)),
    exp_log (hp.powerSum_pos q)]
  simp only [powerSum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem Law.encode_add (hp : Law p) (q b : ℝ) :
    encode q (renyi q p + b) = ∑ i, p i * encode q (-log (p i) + b) := by
  simp only [shift, hp.encode_renyi, charge, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.sum, one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end EntropyIncidence
