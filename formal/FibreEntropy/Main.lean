import FibreEntropy.CodeBound
import FibreEntropy.Conditional

/-!
# The fibre entropy inequalities, with explicit absolute constants
-/

open MeasureTheory TwoStrips Real

namespace FibreEntropy
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P a d N M : ℕ} {B : Sites}

theorem Separates.entropy (h : Separates P a d B)
    (ha : 2 ≤ a) (hd : 0 < d)
    (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (hN : ∀ q ∈ B, q.1+q.2 ≤ N)
    (hM : (a*P+1)^N ≤ d*M) :
    max (fibreEntropy μ d) (gridEntropy μ (d*M) - tailEntropy μ d M) ≤
      (B.card : ℝ) * (10 * profile ((a : ℝ)^2 * energy μ)) := by
  have ht := observation_tail (cell_obs M) d
  have hdec : ∀ x y, cell M (tail d x) = cell M (tail d y) →
      (∀ q ∈ B, carry P a x q = carry P a y q) →
        cell d x = cell d y ∧ cell (d*M) x = cell (d*M) y := by
    intro x y he hc
    rw [cell_eq, digit_tail, digit_tail] at he
    rw [cell_eq, cell_eq]
    exact h.finite hd hN hM he hc
  apply max_le
  · refine (fibre_le (cell_obs M) d).trans ?_
    apply carry_entropy ha hP hQ ((cell_obs d).pair ht) ht
    intro x y he hc
    exact Prod.ext (hdec x y he hc).1 he
  · exact carry_entropy ha hP hQ (cell_obs (d*M)) ht
      (fun x y he hc => (hdec x y he hc).2)

theorem side_bound (ha : 2 ≤ a) (hd : 2 ≤ d) :
    side a d ^ 2 ≤ 1 + log d / scale a := by
  have hA := scale_ge_one ha
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < scale a)
  rw [(side_bounds ha hd).2.1, mul_add, mul_one, mul_div_cancel₀ _ (by linarith : scale a ≠ 0)]
  apply max_le (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

def precision (a d : ℕ) : ℕ := ⌈40000000*side a d^2⌉₊

def entropyLimit (a d : ℕ) (μ : Measure ℝ) : ℝ :=
  1000000000000 * (1 + log d / scale a) * profile ((a : ℝ)^2 * energy μ)

theorem fibre_entropy_finite (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1))
    (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (hM : (a*P+1)^precision a d ≤ d*M) :
    max (fibreEntropy μ d) (gridEntropy μ (d*M) - tailEntropy μ d M) ≤
      entropyLimit a d μ := by
  obtain ⟨B,hc,ho,h⟩ := separating_record ha hd hU hcrit
  have hN : ∀ q ∈ B, q.1+q.2 ≤ precision a d := by
    intro q hq
    have hle : ((q.1+q.2+1 : ℕ) : ℝ) ≤ precision a d := (ho q hq).trans (Nat.le_ceil _)
    exact (Nat.le_succ _).trans (Nat.cast_le.mp hle)
  refine (h.entropy ha (by omega) hP hQ hN hM).trans ?_
  have hi := side_bound ha hd
  have h₁ : (B.card : ℝ)*10 ≤ 1000000000000*(1 + log d / scale a) := by linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁
    (profile_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg _)))

theorem fibre_entropy (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1))
    (hP : Invariant μ P) (hQ : Invariant μ (a*P+1)) :
    fibreEntropy μ d ≤ entropyLimit a d μ := by
  let M := (a*P+1)^precision a d
  have hM : M ≤ d*M := Nat.le_mul_of_pos_left _ (by omega)
  exact (le_max_left _ _).trans (fibre_entropy_finite ha hd hU hcrit hP hQ hM)

end
end FibreEntropy
