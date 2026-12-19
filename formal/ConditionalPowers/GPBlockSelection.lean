import ConditionalPowers.GPGridAverage
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Select one orbit offset for many blocks at once. Only a finite
directional average is used. No rate of equidistribution is needed.
-/

noncomputable section
namespace ConditionalPowers.GPBlockSelection

open Finset GPWords GPDirectionGrid GPCollisionBlocks GPGridAverage

private theorem product {L : ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {a : ℝ} (ha : 0 < a) (h : (∑ i ∈ range L, f i) ≤ L * a) :
    (∏ i ∈ range L, f i) ≤ a^L := by
  have h0 : (∑ i ∈ range L, (f i / a - 1)) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,mul_one,sub_nonpos]
    exact (div_le_iff₀ ha).mpr h
  have h1 : (∏ i ∈ range L, f i / a) ≤ ∏ i ∈ range L, Real.exp (f i / a - 1) := by
    apply prod_le_prod (fun i _ => div_nonneg (hf i) ha.le)
    intro i _
    simpa using Real.add_one_le_exp (f i / a - 1)
  rw [prod_div_distrib,prod_const,card_range,← Real.exp_sum] at h1
  have h2 := h1.trans ((Real.exp_le_exp.mpr h0).trans_eq Real.exp_zero)
  simpa using (div_le_iff₀ (pow_pos ha L)).mp h2

private theorem choose_offset {n : ℕ} (q : Index n → ℕ)
    (hq : ∀ v : Circle, (∑ j, factor n (v * spin (q j))) ≤ 40016)
    (L : ℕ) (v : Circle) :
    ∃ j : Index n, (∏ i ∈ range L, factor n (v * spin (q j) * spin (i*n))) ≤
      (40016 / scale n)^L := by
  let f (j : Index n) (i : ℕ) := factor n (v * spin (q j) * spin (i*n))
  have h (i : ℕ) : (∑ j, f j i) ≤ 40016 := by
    have e (j : Index n) : v * spin (q j) * spin (i*n) = v * spin (i*n) * spin (q j) := by
      ac_rfl
    simp only [f,e]
    exact hq _
  have total : (∑ j, ∑ i ∈ range L, f j i) ≤ L * (40016 : ℝ) := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  have good : ∃ j, (∑ i ∈ range L, f j i) ≤ L * (40016 / scale n) := by
    by_contra! bad
    have non : (univ : Finset (Index n)).Nonempty := ⟨⟨0,by positivity⟩,mem_univ _⟩
    have lt := sum_lt_sum_of_nonempty non (fun j _ => bad j)
    have eq : (∑ _ : Index n, (L : ℝ) * (40016 / scale n)) = L * (40016 : ℝ) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      unfold scale
      field_simp
    exact lt.not_ge (total.trans_eq eq.symm)
  obtain ⟨j,hj⟩ := good
  exact ⟨j,product (f j) (fun _ => factor_nonneg _ _)
    (div_pos (by norm_num) (scale_pos n)) hj⟩

theorem runs (n L : ℕ) (v : Circle) :
    factor (L*n) v ≤ 4 * ∏ i ∈ range L, factor n (v * spin (i*n)) := by
  induction L with
  | zero => simpa using factor_le 0 v
  | succ L ih =>
    rw [Nat.succ_mul,prod_range_succ,← mul_assoc]
    exact (factor_add (L*n) n v).trans
      (mul_le_mul_of_nonneg_right ih (factor_nonneg _ _))

/-- The initial and terminal fragments are bounded by an additive
number of digits Q depending only on the fixed block length. -/
theorem estimate (n : ℕ) :
    ∃ Q : ℕ, ∀ (L : ℕ) (v : Circle),
      factor (Q + L*n) v ≤ 64 * (40016 / scale n)^L := by
  obtain ⟨q,hq⟩ := uniform n
  let Q := univ.sup q
  refine ⟨Q,?_⟩
  intro L v
  obtain ⟨j,hj⟩ := choose_offset q hq L v
  have bound : q j ≤ Q := le_sup (f:=q) (mem_univ j)
  have r := (runs n L (v * spin (q j))).trans
    (mul_le_mul_of_nonneg_left hj (by norm_num))
  have first : factor (q j + L*n) v ≤ 16 * (40016 / scale n)^L := by
    refine (factor_add _ _ _).trans ?_
    exact (mul_le_mul (factor_le _ _) r (factor_nonneg _ _) (by norm_num)).trans_eq (by ring)
  rw [show Q + L*n = q j + L*n + (Q - q j) by omega]
  refine (factor_add _ _ _).trans ?_
  have nn : 0 ≤ 16 * (40016 / scale n)^L := (factor_nonneg _ _).trans first
  exact (mul_le_mul first (factor_le _ _) (factor_nonneg _ _) nn).trans_eq (by ring)

end ConditionalPowers.GPBlockSelection
