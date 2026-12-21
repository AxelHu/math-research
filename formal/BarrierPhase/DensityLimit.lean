import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# A uniform limit from oscillation on doubled time intervals

The end of Section 6 of the density supplement to Preprint 316.
The intended product is F n z = M_n(z) L_z(n). Only the estimates
for the product enter this step, so the parameter set has no topology.
-/

noncomputable section

namespace BarrierPhase.Density

open Filter Topology Real

variable {N : ℕ} {K κ : ℝ}

/-- The sum of the dyadic geometric majorant starting at unit scale. -/
def dyadicLoss (K κ : ℝ) : ℝ := K / (1 - (2 : ℝ) ^ (-κ))

theorem dyadicLoss_nonneg (hK : 0 ≤ K) (hκ : 0 < κ) : 0 ≤ dyadicLoss K κ := by
  have hlt := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hκ)
  exact div_nonneg hK (sub_nonneg.mpr hlt.le)

private theorem dyadicLoss_split (K : ℝ) (hκ : 0 < κ) :
    K + dyadicLoss K κ * (2 : ℝ) ^ (-κ) = dyadicLoss K κ := by
  have hlt := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hκ)
  have he : dyadicLoss K κ * (1 - (2 : ℝ) ^ (-κ)) = K :=
    div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  linarith

/-- Extend an estimate on each full interval [n,2n] to every q ≥ n.
Splitting at 2n leaves a shorter interval, with the loss reduced by
the factor 2^(-κ). The final piece may end anywhere up to the next doubling. -/
theorem dyadic_power_tail {u : ℕ → ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hblock : ∀ n ≥ N, ∀ q, n ≤ q → q ≤ 2 * n →
      |u q - u n| ≤ K * (n : ℝ) ^ (-κ))
    (n : ℕ) (hn : N ≤ n) (q : ℕ) (hq : n ≤ q) :
    |u q - u n| ≤ dyadicLoss K κ * (n : ℝ) ^ (-κ) := by
  have hD := dyadicLoss_nonneg hK hκ
  have hsplit := dyadicLoss_split K hκ
  have hKD : K ≤ dyadicLoss K κ := by
    calc
      K ≤ K + dyadicLoss K κ * (2 : ℝ) ^ (-κ) := le_add_of_nonneg_right (by positivity)
      _ = _ := hsplit
  suffices tail : ∀ d n : ℕ, N ≤ n → n ≤ q → q ≤ n + d →
      |u q - u n| ≤ dyadicLoss K κ * (n : ℝ) ^ (-κ) from
    tail q n hn hq (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj hjq hd
    have he : q = j := by omega
    rw [he, sub_self, abs_zero]
    positivity
  | succ d ih =>
    intro j hj hjq hd
    by_cases h : q ≤ 2 * j
    · exact (hblock j hj q hjq h).trans (mul_le_mul_of_nonneg_right hKD (by positivity))
    have hnext := ih (2 * j) (by omega) (by omega) (by omega)
    have hfirst := hblock j hj (2 * j) (by omega) le_rfl
    calc
      |u q - u j| ≤ |u q - u (2 * j)| + |u (2 * j) - u j| := abs_sub_le _ _ _
      _ ≤ dyadicLoss K κ * ((2 * j : ℕ) : ℝ) ^ (-κ) + K * (j : ℝ) ^ (-κ) :=
        add_le_add hnext hfirst
      _ = (K + dyadicLoss K κ * (2 : ℝ) ^ (-κ)) * (j : ℝ) ^ (-κ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
        ring
      _ = _ := by rw [hsplit]

private theorem power_error_zero (C : ℝ) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-κ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-κ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using ht.const_mul C

private theorem limit_from_tail {u : ℕ → ℝ} {D : ℝ} (hκ : 0 < κ)
    (htail : ∀ n ≥ N, ∀ q ≥ n, |u q - u n| ≤ D * (n : ℝ) ^ (-κ)) :
    ∃ b : ℝ, ∀ n ≥ N, |b - u n| ≤ D * (n : ℝ) ^ (-κ) := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop N).and
      ((power_error_zero D hκ).eventually (gt_mem_nhds hε))).exists
    refine ⟨n, fun q hq => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (htail n hn q hq) he
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, fun n hn => le_of_tendsto (hb.sub_const (u n)).abs ?_⟩
  filter_upwards [eventually_ge_atTop n] with q hq
  exact htail n hn q hq

private theorem exp_diff_upper {x y U : ℝ} (hx : x ≤ U) :
    exp x - exp y ≤ exp U * |x - y| := by
  have h := add_one_le_exp (y - x)
  rw [exp_sub, le_div_iff₀ (exp_pos x)] at h
  calc
    exp x - exp y ≤ exp x * (x - y) := by linarith
    _ ≤ exp x * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le
    _ ≤ exp U * |x - y| := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (abs_nonneg _)

private theorem exp_lipschitz_below {x y U : ℝ} (hx : x ≤ U) (hy : y ≤ U) :
    |exp x - exp y| ≤ exp U * |x - y| := by
  refine abs_le.mpr ⟨?_, exp_diff_upper hx⟩
  rw [neg_le, neg_sub, abs_sub_comm]
  exact exp_diff_upper hy

/-- The bound for both the initial-to-current and initial-to-limit
logarithmic displacements is taken from the whole tail starting at N. -/
def logEnvelope (N : ℕ) (B K κ : ℝ) : ℝ :=
  B + dyadicLoss K κ * (N : ℝ) ^ (-κ)

/-- Proposition 6.1, with explicit uniform bounds and the same exponent κ.
The input is the log ratio estimate, including every partial dyadic block.
The output gives both uniform convergence and a quantitative rate on the
original positive product. -/
theorem dyadic_log_limit {Z : Type*} {F : ℕ → Z → ℝ} {B : ℝ}
    (hN : 1 ≤ N) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hpos : ∀ n ≥ N, ∀ z, 0 < F n z)
    (hinit : ∀ z, |log (F N z)| ≤ B)
    (hblock : ∀ n ≥ N, ∀ q, n ≤ q → q ≤ 2 * n → ∀ z,
      |log (F n z / F q z)| ≤ K * (n : ℝ) ^ (-κ)) :
    ∃ A : Z → ℝ, TendstoUniformly F A atTop ∧
      0 < exp (-logEnvelope N B K κ) ∧
      (∀ z, exp (-logEnvelope N B K κ) ≤ A z ∧ A z ≤ exp (logEnvelope N B K κ)) ∧
      (∀ n ≥ N, ∀ z, exp (-logEnvelope N B K κ) ≤ F n z ∧
        F n z ≤ exp (logEnvelope N B K κ)) ∧
      (∀ n ≥ N, ∀ z, |log (A z) - log (F n z)| ≤ dyadicLoss K κ * (n : ℝ) ^ (-κ)) ∧
      ∀ n ≥ N, ∀ z, |F n z - A z| ≤
        exp (logEnvelope N B K κ) * dyadicLoss K κ * (n : ℝ) ^ (-κ) := by
  have htail (z : Z) : ∀ n ≥ N, ∀ q ≥ n, |log (F q z) - log (F n z)| ≤
      dyadicLoss K κ * (n : ℝ) ^ (-κ) := by
    apply dyadic_power_tail (u := fun j => log (F j z)) hN hK hκ
    intro n hn q hnq hq
    have hb := hblock n hn q hnq hq z
    rw [log_div (hpos n hn z).ne' (hpos q (hn.trans hnq) z).ne', abs_sub_comm] at hb
    exact hb
  choose b hb using fun z => limit_from_tail (u := fun j => log (F j z)) hκ (htail z)
  let U := logEnvelope N B K κ
  have hbound (z : Z) (y : ℝ)
      (hy : |y - log (F N z)| ≤ dyadicLoss K κ * (N : ℝ) ^ (-κ)) : |y| ≤ U := by
    calc
      |y| = |y - log (F N z) + log (F N z)| := by rw [sub_add_cancel]
      _ ≤ |y - log (F N z)| + |log (F N z)| := abs_add_le _ _
      _ ≤ dyadicLoss K κ * (N : ℝ) ^ (-κ) + B := add_le_add hy (hinit z)
      _ = U := add_comm _ _
  have hlim (z : Z) : |b z| ≤ U := hbound z _ (hb z N le_rfl)
  have hnow (n : ℕ) (hn : N ≤ n) (z : Z) : |log (F n z)| ≤ U :=
    hbound z _ (htail z N le_rfl n hn)
  have herror (n : ℕ) (hn : N ≤ n) (z : Z) :
      |F n z - exp (b z)| ≤ exp U * dyadicLoss K κ * (n : ℝ) ^ (-κ) := by
    have he := exp_lipschitz_below (abs_le.mp (hlim z)).2 (abs_le.mp (hnow n hn z)).2
    rw [exp_log (hpos n hn z), abs_sub_comm] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (hb z n hn) (exp_pos _).le)
  refine ⟨fun z => exp (b z), ?_, exp_pos _, ?_, ?_, ?_, herror⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht := power_error_zero (exp U * dyadicLoss K κ) hκ
    filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds hε)] with n hn he
    intro z
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (herror n hn z) he
  · intro z
    exact ⟨exp_le_exp.mpr (abs_le.mp (hlim z)).1, exp_le_exp.mpr (abs_le.mp (hlim z)).2⟩
  · intro n hn z
    obtain ⟨hl, hu⟩ := abs_le.mp (hnow n hn z)
    have he := And.intro (exp_le_exp.mpr hl) (exp_le_exp.mpr hu)
    rwa [exp_log (hpos n hn z)] at he
  · intro n hn z
    rw [log_exp]
    exact hb z n hn

end BarrierPhase.Density
