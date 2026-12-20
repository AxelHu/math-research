import PowerRecovery.Moments
import Mathlib.LinearAlgebra.Lagrange

/-! Exact interpolation for Stieltjes responses. The requested powers
may coincide or vanish. Only the component parameters are distinct. -/

noncomputable section
namespace PowerRecovery

open Finset Polynomial

variable {n : ℕ}

def denominator (z : Fin n → ℝ) : ℝ[X] := ∏ i, (X + C (z i))

def coeff (a : Fin (n+1) → ℝ) (z : Fin n → ℝ) (v : ℝ) (j : Fin (n+1)) : ℝ :=
  (denominator z).eval (a j) / (denominator z).eval v *
    (Lagrange.basis univ a j).eval v

theorem denominator_eval (z : Fin n → ℝ) (v : ℝ) :
    (denominator z).eval v = ∏ i, (v+z i) := by
  simp [denominator, eval_prod]

theorem denominator_pos {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) {v : ℝ} (hv : 0 < v) :
    0 < (denominator z).eval v := by
  rw [denominator_eval]
  exact prod_pos (fun i _ => add_pos_of_pos_of_nonneg hv (hz i))

theorem denominator_degree (z : Fin n → ℝ) :
    (denominator z).natDegree ≤ n := by
  unfold denominator
  refine le_trans (Polynomial.natDegree_prod_le (s := univ) (f := fun i => X + C (z i))) ?_
  simp

theorem interpolate (a : Fin (n+1) → ℝ) (ha : Function.Injective a)
    (z : Fin n → ℝ) (v : ℝ) :
    (denominator z).eval v =
      ∑ j, (denominator z).eval (a j) * (Lagrange.basis univ a j).eval v := by
  have hd : (denominator z).degree < ↑(univ : Finset (Fin (n+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (denominator_degree z)
  have e := Lagrange.eq_interpolate (ha.injOn (s := (univ : Finset (Fin (n+1))))) hd
  have h := congrArg (Polynomial.eval v) e
  simpa only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C] using h

theorem coeff_sum {a : Fin (n+1) → ℝ} (ha : Function.Injective a)
    {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) {v : ℝ} (hv : 0 < v) :
    ∑ j, coeff a z v j = 1 := by
  have h := (denominator_pos hz hv).ne'
  apply mul_left_cancel₀ h
  rw [mul_one, mul_sum]
  refine (sum_congr rfl ?_).trans (interpolate a ha z v).symm
  intro j _
  rw [coeff, ← mul_assoc, mul_div_cancel₀ _ h]

theorem denominator_replace {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i)
    {v : ℝ} (hv : 0 < v) (i : Fin n) :
    (denominator (Function.update z i 0)).eval v =
      (denominator z).eval v * response v (z i) := by
  rw [denominator_eval, denominator_eval, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => v+z j) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, (v + Function.update z i 0 j)) =
      ∏ j ∈ univ.erase i, (v+z j) := by
    refine prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hvi := (add_pos_of_pos_of_nonneg hv (hz i)).ne'
  rw [h, Function.update_self, add_zero, response]
  field_simp

theorem coeff_response {a : Fin (n+1) → ℝ} (ha : Function.Injective a)
    (hp : ∀ j, 0 < a j) {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) {v : ℝ} (hv : 0 < v)
    (i : Fin n) :
    ∑ j, coeff a z v j * response (a j) (z i) = response v (z i) := by
  have h := (denominator_pos hz hv).ne'
  apply mul_left_cancel₀ h
  rw [mul_sum, ← denominator_replace hz hv, interpolate a ha (Function.update z i 0)]
  apply sum_congr rfl
  intro j _
  rw [denominator_replace hz (hp j), coeff, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h]
  ring

end PowerRecovery
