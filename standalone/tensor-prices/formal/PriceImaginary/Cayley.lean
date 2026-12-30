module
public import PriceImaginary.Descent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The projective evaluation chart

Every norm-one element other than one comes from a finite evaluation
point. This is proved by writing its inverse coordinate and descending
it by Frobenius. We also track the cleared polynomial at infinity.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine

open Polynomial Roots Finset

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

local notation "ι" => algebraMap K E
local notation "φ" => FiniteField.frobeniusAlgHom K E

namespace Data

variable {D : K} {s k : ℕ} (d : Data K E D s k)

theorem minus_ne (t : K) : ι t - d.θ ≠ 0 := sub_ne_zero.mpr (d.outside t)

theorem plus_ne (t : K) : ι t + d.θ ≠ 0 := by
  intro ht
  apply d.outside (-t)
  rw [map_neg]
  exact neg_eq_iff_add_eq_zero.mpr ht

def point (t : K) : GroupOf E (2*(s*k)) := by
  let a := (ι t + d.θ) / (ι t - d.θ)
  have ha : a ≠ 0 := div_ne_zero (d.plus_ne t) (d.minus_ne t)
  refine ⟨Units.mk0 a ha, (mem_rootsOfUnity' ..).mpr ?_⟩
  have he : φ a = a⁻¹ := by
    rw [show a = _ / _ from rfl, map_div₀, map_add, map_sub, AlgHom.commutes, d.flip,
      sub_neg_eq_add, ← sub_eq_add_neg, inv_div]
  change a ^ (2*(s*k)) = 1
  rw [← d.size, pow_succ]
  change φ a * a = 1
  rw [he, inv_mul_cancel₀ ha]

theorem val_point (t : K) :
    val (d.point t) = (ι t + d.θ) / (ι t - d.θ) := rfl

theorem coordinate (t : K) :
    d.θ * (val (d.point t) + 1) = ι t * (val (d.point t) - 1) := by
  rw [val_point]
  have := d.minus_ne t
  field_simp
  ring

theorem covers (w : GroupOf E (2*(s*k))) (hw : w ≠ 1) :
    ∃ t : K, d.point t = w := by
  have h₀ := val_ne w
  have h₁ : val w - 1 ≠ 0 := sub_ne_zero.mpr fun e => hw (val_injective e)
  let b := d.θ * (val w + 1) / (val w - 1)
  have hb : φ b = b := by
    have h₁' : 1 - val w ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h₁).symm
    dsimp only [b]
    rw [map_div₀, map_mul, d.flip, map_add, map_sub, map_one, d.invert (val_pow w) h₀]
    field_simp
    ring
  obtain ⟨t,ht⟩ := descend hb
  refine ⟨t, val_injective ?_⟩
  rw [val_point, div_eq_iff (d.minus_ne t), ht]
  dsimp only [b]
  field_simp
  ring

/-- The degree-e fractional linear substitution, with its denominator
cleared before evaluation. -/
noncomputable def chart (P : K[X]) : E[X] :=
  ∑ i ∈ range (2*s+1),
    C (ι (P.coeff i)) * (C d.θ * (X + C 1)) ^ i * (X - C 1) ^ (2*s-i)

theorem chart_degree (P : K[X]) : (d.chart P).natDegree ≤ 2*s := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans
  rw [natDegree_pow, natDegree_pow, natDegree_X_sub_C, mul_one]
  have ht := (natDegree_C_mul_le d.θ (X + C 1)).trans_eq (natDegree_X_add_C _)
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left i ht) _).trans (by omega)

theorem chart_eval (P : K[X]) (hp : P.natDegree ≤ 2*s) (t : K) :
    (d.chart P).eval (val (d.point t)) =
      ι (P.eval t) * (val (d.point t) - 1) ^ (2*s) := by
  rw [chart, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_sub, d.coordinate,
    map_mul, map_pow]
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem chart_infinity (P : K[X]) :
    (d.chart P).eval 1 = ι (P.coeff (2*s)) * (2*d.θ) ^ (2*s) := by
  rw [chart, eval_finsetSum, sum_eq_single_of_mem (2*s) (self_mem_range_succ _)]
  · simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, Nat.sub_self, pow_zero,
      mul_one, one_add_one_eq_two, mul_comm d.θ]
  · intro i hi hn
    have h : 2*s - i ≠ 0 := by have := mem_range.mp hi; omega
    simp [zero_pow h]

end Data

end PhasePrices.Imaginary.Affine
