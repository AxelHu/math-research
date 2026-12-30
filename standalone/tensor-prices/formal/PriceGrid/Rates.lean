module

public import PriceGrid.Dimensions

/-!
# Boundary density at first order

For r primary coordinates the ratio of boundary to interior, multiplied
by the side length, tends to r. In particular every sublinear coefficient
times the total exterior log dimension is negligible per internal copy.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open Real Filter Topology

theorem first_order (J : Type) [Fintype J] :
    Tendsto (fun n : ℕ => (n : ℝ) * excess J n / (n : ℝ) ^ Fintype.card J)
      atTop (𝓝 (Fintype.card J : ℝ)) := by
  have h₁ : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have h₂ := tendsto_finsetSum (Finset.range (Fintype.card J)) fun i _ => h₁.pow i
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have he : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [excess, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ n) _),Nat.cast_pow,
    Nat.cast_pow,mul_div_assoc,sub_div,div_self (pow_ne_zero _ he),
    ← div_pow,Nat.cast_succ,add_div,div_self he,← mul_geom_sum,
    add_sub_cancel_left,← mul_assoc,mul_one_div_cancel he,one_mul]

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable (F : ∀ i, Factors (G i))

theorem charge_rate :
    Tendsto (fun n : ℕ => (n : ℝ) * log (Nat.card (Exterior F n)) / (n : ℝ) ^ Fintype.card (Fine F))
      atTop (𝓝 (Fintype.card (Fine F) * log (Nat.card ((i : I) → G i)))) := by
  refine ((first_order (Fine F)).mul_const (log (Nat.card ((i : I) → G i)))).congr fun n => ?_
  rw [total_exterior,Nat.cast_pow,log_pow,div_mul_eq_mul_div,mul_assoc]

theorem sublinear_charge (a : ℕ → ℝ) (ha : Tendsto (fun n => a n / n) atTop (𝓝 0)) :
    Tendsto (fun n => a n * log (Nat.card (Exterior F n)) / (n : ℝ) ^ Fintype.card (Fine F))
      atTop (𝓝 0) := by
  have he := ha.mul (charge_rate F)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end PhasePrices.Grid
