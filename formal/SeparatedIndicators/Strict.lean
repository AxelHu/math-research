import SeparatedIndicators.Box

/-!
Strict cost loss for all blocks containing at least two transfers.
The bound on the sum of squared weights is uniform in the length.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

theorem geometric_weights {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 415/1000) (n : ℕ) :
    ∑ i ∈ range n, (w^(i+1))^2 ≤ (457/1000 : ℝ)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : ∑ i ∈ range (n+1), (w^(i+1))^2 =
        (1+∑ i ∈ range n, (w^(i+1))^2)*w^2 := by
      rw [sum_range_succ',add_mul,one_mul,sum_mul,add_comm]
      simp only [zero_add,pow_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ w (i+1),mul_pow]
    rw [h]
    have hh : w^2 ≤ (415/1000 : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (by norm_num : (0:ℝ) ≤ 415/1000) hw)]
    refine (mul_le_mul_of_nonneg_right (add_le_add_right ih 1) (sq_nonneg w)).trans ?_
    linarith only [hh]

theorem strict_block {p S r z : ℝ} (hS : 2 ≤ S) (hz : 0 ≤ z)
    (hu : z ≤ 1171/1000) (hp : p^2 ≤ (457/1000)^2*S)
    (hr : r ≤ S/1000000) :
    (z+p)^2+r < z^2+S := by
  have hm := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hz (by norm_num : (0:ℝ) ≤ 1171/1000))
  linarith only [sq_nonneg (2*p-z),hm,hS,hp,hr]

theorem long_loss {ι : Type*} (s : Finset ι) (z u q : ι → ℝ) {Z : ℝ}
    (hc : 2 ≤ s.card) (hz : ∀ i ∈ s, 1 ≤ z i)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1/1000)
    (hq : ∑ i ∈ s, (q i)^2 ≤ (457/1000 : ℝ)^2)
    (hp : 0 ≤ Z) (ht : Z ≤ 1171/1000) :
    (Z+∑ i ∈ s, q i*(z i-u i))^2 + (∑ i ∈ s, (u i)^2) <
      Z^2 + ∑ i ∈ s, (z i)^2 := by
  have hsum : (s.card : ℝ) ≤ ∑ i ∈ s, (z i)^2 := by
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        nlinarith only [hz i hi,sq_nonneg (z i-1)]
  refine strict_block ((show (2:ℝ) ≤ s.card by exact_mod_cast hc).trans hsum) hp ht ?_ ?_
  · have hv : ∑ i ∈ s, (z i-u i)^2 ≤ ∑ i ∈ s, (z i)^2 := by
      apply sum_le_sum
      intro i hi
      have he := hu i hi
      nlinarith only [mul_nonneg he.1 (show 0 ≤ 2*z i-u i by linarith [hz i hi,he.2])]
    refine (sum_mul_sq_le_sq_mul_sq s q (fun i => z i-u i)).trans ?_
    exact mul_le_mul hq hv (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · calc
      _ ≤ ∑ _i ∈ s, (1:ℝ)/1000000 := by
        apply sum_le_sum
        intro i hi
        have he := hu i hi
        nlinarith only [mul_nonneg (sub_nonneg.mpr he.2)
          (add_nonneg he.1 (by norm_num : (0:ℝ) ≤ 1/1000))]
      _ = (s.card : ℝ)/1000000 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hsum (by norm_num)

end SeparatedIndicators.Obstacle
