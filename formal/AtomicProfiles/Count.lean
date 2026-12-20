import AtomicProfiles.Short
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting short strings over a nine-symbol alphabet without assuming
a distribution on the transmitted strings. -/

noncomputable section
namespace AtomicProfiles
open Finset Real

abbrev Letter := Fin 9
def unitCost (j : ℕ) (x : Letter) : ℕ := if x = 0 then 0 else j+1

variable {I : Type*} [Fintype I] [DecidableEq I]

def totalCost (v : I → ℕ) (w : I → Letter) := ∑ i, unitCost (v i) (w i)
def factor (j : ℕ) := 8 * (16:ℝ)⁻¹ ^ (j+1)

lemma letter_sum (j : ℕ) :
    ∑ x : Letter, (16:ℝ)⁻¹ ^ unitCost j x = 1 + factor j := by
  rw [Fin.sum_univ_succ]
  simp [unitCost, factor]

lemma mass_sum (v : I → ℕ) :
    ∑ w : I → Letter, (16:ℝ)⁻¹ ^ totalCost v w ≤ exp (∑ i, factor (v i)) := by
  have he (w : I → Letter) :
      (16:ℝ)⁻¹ ^ totalCost v w = ∏ i, (16:ℝ)⁻¹ ^ unitCost (v i) (w i) := by
    rw [totalCost, prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : I => Letter)
    (fun i x => (16:ℝ)⁻¹ ^ unitCost (v i) x), Real.exp_sum]
  apply prod_le_prod
  · intro i _
    exact sum_nonneg fun _ _ => by positivity
  intro i _
  rw [letter_sum, add_comm]
  exact Real.add_one_le_exp _

theorem count_bound (v : I → ℕ) {M : ℕ} (A : Finset (I → Letter))
    (hc : ∀ w ∈ A, totalCost v w ≤ M) :
    (A.card : ℝ) ≤ 16^M * exp (∑ i, factor (v i)) := by
  have h₁ (w) (hw : w ∈ A) : (16:ℝ)⁻¹ ^ M ≤ (16:ℝ)⁻¹ ^ totalCost v w :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hc w hw)
  have h₂ := sum_le_sum h₁
  rw [sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv] at h₂
  apply (div_le_iff₀' (show (0:ℝ) < 16^M by positivity)).mp
  apply h₂.trans
  apply le_trans _ (mass_sum v)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

end AtomicProfiles
