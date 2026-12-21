import AtomPerturbations.PowerNonzero
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-! # The two-atom functional equation as a formal power series
The change of variable r = -2x gives the equation below over ℚ.
Only formal substitutions at a series with zero constant term occur.
-/

namespace AtomPerturbations.Power
open PowerSeries Finset

noncomputable def defect (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (1 + 2 * X) * F.subst (X + X ^ 2) - F

def Solves (F : ℚ⟦X⟧) : Prop := (1 + X) * defect F = 2 * X

private theorem power_coeff (i n : ℕ) :
    coeff n ((X + X ^ 2 : ℚ⟦X⟧) ^ i) =
      if i ≤ n then (i.choose (n - i) : ℚ) else 0 := by
  rw [show (X + X ^ 2 : ℚ⟦X⟧) = X * (1 + X) by ring, mul_pow, coeff_X_pow_mul']
  split
  · rw [← Polynomial.coeff_one_add_X_pow ℚ, ← Polynomial.coeff_coe,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]
  · rfl

private theorem substituted_coeff (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X + X ^ 2)) =
      ∑ i ∈ range (n + 1), coeff i F * (i.choose (n - i) : ℚ) := by
  have hs : HasSubst (X + X ^ 2 : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero (by
      change constantCoeff (X + X ^ 2 : ℚ⟦X⟧) = 0
      simp)
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · apply sum_congr rfl
    intro i hi
    rw [power_coeff, if_pos (Nat.le_of_lt_succ (mem_range.mp hi)), smul_eq_mul]
  intro i hi
  by_contra h
  have hn : ¬ i ≤ n := by simpa [Nat.lt_succ_iff] using h
  exact (Function.mem_support.mp hi) (by rw [power_coeff, if_neg hn, smul_zero])

private theorem defect_zero (F : ℚ⟦X⟧) : coeff 0 (defect F) = 0 := by
  unfold defect
  rw [add_mul, one_mul, mul_assoc, two_mul, map_sub, map_add, map_add, coeff_zero_X_mul,
    substituted_coeff]
  simp

private theorem defect_succ (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (defect F) =
      ∑ i ∈ range (n + 1), coeff i F *
        ((i.choose (n - i + 1) : ℚ) + 2 * i.choose (n - i)) := by
  unfold defect
  rw [add_mul, one_mul, mul_assoc, two_mul, map_sub, map_add, map_add,
    coeff_succ_X_mul, substituted_coeff, substituted_coeff, sum_range_succ _ (n + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_right_comm, add_sub_cancel_right, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n + 1 - i = n - i + 1 by omega]
  ring

private theorem solves_iff (F : ℚ⟦X⟧) :
    Solves F ↔ ∀ n : ℕ, coeff (n + 1) (defect F) = (if Even n then 2 else -2 : ℚ) := by
  have hzero := defect_zero F
  unfold Solves
  rw [add_mul, one_mul, two_mul]
  constructor
  · intro he n
    induction n with
    | zero =>
      have h := congrArg (coeff 1) he
      rw [map_add, coeff_succ_X_mul 0, hzero, add_zero, map_add, coeff_one_X] at h
      simpa [one_add_one_eq_two] using h
    | succ n ih =>
      have h := congrArg (coeff (n + 1 + 1)) he
      rw [map_add, coeff_succ_X_mul, ih, map_add, coeff_X, if_neg (show n + 1 + 1 ≠ 1 by omega)] at h
      by_cases hpar : Even n <;> simp only [Nat.even_add_one, hpar, not_true_eq_false,
        not_false_eq_true, if_true, if_false] at h ⊢ <;> linarith
  intro he
  apply PowerSeries.ext
  intro n
  rcases n with _ | (_ | n)
  · rw [map_add, hzero, coeff_zero_X_mul, map_add, coeff_zero_X]
  · rw [map_add, coeff_succ_X_mul 0, hzero, he, map_add, coeff_one_X]
    norm_num
  · rw [map_add, coeff_succ_X_mul, he, he, map_add, coeff_X, if_neg (show n + 1 + 1 ≠ 1 by omega)]
    by_cases hpar : Even n <;> norm_num [Nat.even_add_one, hpar]


private theorem integrated_factor (i k : ℕ) :
    ((i.choose (k + 1) : ℚ) + 2 * i.choose k) =
      ((i : ℚ) + k + 2) * (i.choose k / ((k : ℚ) + 1)) := by
  have h := Nat.add_one_mul_choose_eq i k
  rw [Nat.choose_succ_succ'] at h
  have hq : ((i : ℚ) + 1) * i.choose k =
      ((i.choose k : ℚ) + i.choose (k + 1)) * (k + 1 : ℚ) := by exact_mod_cast h
  field_simp
  linarith

private theorem defect_expansion (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (defect F) =
      (n + 2 : ℚ) * (coeff n F +
        ∑ j ∈ Ico 2 (n + 2), weight (n + 2) j * coeff (n + 1 - j) F) := by
  rw [defect_succ, sum_range_succ, add_comm, mul_add (n + 2 : ℚ) (coeff n F)]
  congr 1
  · simp only [Nat.sub_self, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.cast_one]
    ring
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_range_reflect _ n, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hs : n + 1 - (2 + i) = n - 1 - i := by omega
  have ht : n - (n - 1 - i) = i + 1 := by omega
  rw [hs, ht, integrated_factor]
  unfold weight
  rw [show n + 2 - 1 - (2 + i) = n - 1 - i by omega, show 2 + i - 1 = i + 1 by omega]
  have hq : ((n - 1 - i : ℕ) : ℚ) + (i + 1 : ℕ) = (n : ℚ) := by
    exact_mod_cast (show n - 1 - i + (i + 1) = n by omega)
  rw [hq, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem coefficient_step (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (defect F) = (if Even n then 2 else -2 : ℚ) ↔
    coeff n F = source (n + 2) -
        ∑ j ∈ Ico 2 (n + 2), weight (n + 2) j * coeff (n + 1 - j) F := by
  unfold source
  simp only [Nat.even_add, even_two, iff_true, Nat.cast_add, Nat.cast_ofNat]
  rw [defect_expansion, eq_sub_iff_add_eq, eq_div_iff (by positivity), mul_comm (n + 2 : ℚ)]

theorem coefficients_of_solves {F : ℚ⟦X⟧} (he : Solves F) (n : ℕ) :
    coeff n F = scalar (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [(coefficient_step F n).mp ((solves_iff F).mp he n), scalar_eq (n + 2)]
    congr 1
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    rw [ih _ (by omega : n + 1 - j < n), show n + 1 - j + 2 = n + 2 + 1 - j by omega]

/-- The formal equation has exactly one rational solution. -/
theorem existsUnique_solves : ∃! F : ℚ⟦X⟧, Solves F := by
  refine ⟨PowerSeries.mk (fun n => scalar (n + 2)), ?_, ?_⟩
  · apply (solves_iff _).mpr
    intro n
    apply (coefficient_step _ n).mpr
    rw [coeff_mk, scalar_eq (n + 2)]
    congr 1
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    rw [coeff_mk, show n + 1 - j + 2 = n + 2 + 1 - j by omega]
  intro G hg
  exact PowerSeries.ext (fun n => by rw [coeff_mk, coefficients_of_solves hg])

/-- In particular there is no exceptional zero, even at small indices. -/
theorem coefficient_ne_zero {F : ℚ⟦X⟧} (he : Solves F) (n : ℕ) :
    coeff n F ≠ 0 := by
  rw [coefficients_of_solves he]
  exact scalar_ne_zero n

end AtomPerturbations.Power
