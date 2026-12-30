module
public import RankTransport.Binary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Laplace comparison with hard success constraints
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open MeasureTheory PhasePrices.SquareRepair

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

def coeff (b w : I → ℝ) (t : ℝ) (i : I) := if b i = 0 then (0:ℝ) else t ^ w i

omit [DecidableEq I] in
lemma coeff_eval (b w : I → ℝ) (t : ℝ) (ht : 0 ≤ t) (hw : 0 ≤ w) (x : I → Bool) :
    evalProduct (coeff b w t) x = if allowed b x then t ^ penalty w x else 0 := by
  by_cases hx : allowed b x
  · rw [ite_eq_left hx, penalty, Real.rpow_sum_of_nonneg ht (fun i _ =>
      mul_nonneg (hw i) (bit_nn _))]
    apply prod_congr rfl
    intro i _
    by_cases h : b i = 0
    · simp [hx i h,bit]
    cases hi : x i <;> simp [bit,coeff,h]
  rw [ite_eq_right hx]
  unfold allowed at hx
  push Not at hx
  obtain ⟨i, h, hi⟩ := hx
  exact prod_eq_zero (mem_univ i) (by simp [coeff,h,show x i = true from by simpa using hi])

omit [DecidableEq I] in
lemma integral_transform (P : Ω → ℝ) (g : Ω → I → Bool) (b w : I → ℝ) (hw : 0 ≤ w) :
    (∫ t : ℝ in (0:ℝ)..1, ∑ x, (if allowed b (g x) then P x else 0) *
      t ^ penalty w (g x)) =
      ∑ x, (if allowed b (g x) then P x else 0) * (weight w (g x))⁻¹ := by
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun x _ => ?_
    have hp := penalty_nn hw (g x)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [weight, Real.one_rpow, Real.zero_rpow (by linarith : penalty w (g x) + 1 ≠ 0)]
    simp [add_comm]
  intro x _
  exact (continuous_const.mul (continuous_id.rpow_const
    (fun _ => Or.inr (penalty_nn hw (g x))))).intervalIntegrable _ _

lemma hLaplace (P : Ω → ℝ) (g : Ω → I → Prop) (b s w : I → ℝ) (hw : 0 ≤ w)
    (h : ∀ T, hits P g T ≤ ∏ i ∈ T, (1 - s i)) :
    (∑ x, (if allowed b (word g x) then P x else 0) * (weight w (word g x))⁻¹)
      ≤ response b s w := by
  unfold response restricted
  rw [← integral_transform P (word g) b w hw, ← integral_transform (binary s) (fun x => x) b w hw]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact (continuous_finsetSum _ (fun x _ =>
      continuous_const.mul (continuous_id.rpow_const (fun _ =>
        Or.inr (penalty_nn hw (word g x)))))).intervalIntegrable _ _
  · exact (continuous_finsetSum _ (fun x _ =>
      continuous_const.mul (continuous_id.rpow_const (fun _ =>
        Or.inr (penalty_nn hw x))))).intervalIntegrable _ _
  intro t ht
  have h0 (i : I) : 0 ≤ coeff b w t i := by
    unfold coeff; split
    · exact le_rfl
    · exact Real.rpow_nonneg ht.1 _
  have h1 (i : I) : coeff b w t i ≤ 1 := by
    unfold coeff; split
    · exact zero_le_one
    · exact Real.rpow_le_one ht.1 ht.2 (hw i)
  have h2 := bounded_product P g s _ h0 h1 h
  simpa only [coeff_eval b w t ht.1 hw, mul_ite, ite_mul, mul_zero, zero_mul] using h2

end
end PhasePrices.RankTransport
