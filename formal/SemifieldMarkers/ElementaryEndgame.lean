import SemifieldMarkers.PositiveLoss
import SemifieldMarkers.FiniteDifferences
namespace SemifieldMarkers.ElementaryEndgame
open Filter
open scoped Topology
theorem eventually_positive_generic (c κ C η : ℝ) (hκ : 3*c < κ)
    (hc : 3*c < η) :
    ∀ᶠ q : ℝ in atTop,
      ∀ α β ζ L ε τ : ℝ, q^(-c) ≤ α → q^(-c) ≤ β →
        0 ≤ ζ → ζ ≤ q^c → 0 ≤ L → L ≤ q^c → 0 ≤ ε → ε ≤ C*q^(-η) →
        0 ≤ τ → τ ≤ 3*q^(-κ) →
        0 < α*β - Real.sqrt (α*β*ζ*ε) - L*τ := by
  have hT1 : Tendsto (fun q : ℝ => q^(3*c-η)) atTop (𝓝 0) := by
    rw [show 3*c-η = -(η-3*c) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hc)
  have hT2 : Tendsto (fun q : ℝ => q^(3*c-κ)) atTop (𝓝 0) := by
    rw [show 3*c-κ = -(κ-3*c) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hκ)
  have hT1' : Tendsto (fun q : ℝ => C*q^(3*c-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT1.const_mul C
  have hB' : Tendsto (fun q : ℝ => 3*q^(3*c-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT2.const_mul (3:ℝ)
  have h1 : ∀ᶠ q : ℝ in atTop, C*q^(3*c-η) < 1/9 :=
    (tendsto_order.mp hT1').2 _ (by norm_num)
  have h2 : ∀ᶠ q : ℝ in atTop, 3*q^(3*c-κ) < 1/3 :=
    (tendsto_order.mp hB').2 _ (by norm_num)
  filter_upwards [Ioi_mem_atTop (1:ℝ),h1,h2] with q hq hCq hBq
  intro α β ζ L ε τ hα hβ hζ hζq hL hLq hε hεq hτ hτq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc (r : ℝ) : 0 < q^r := Real.rpow_pos_of_pos hq0 _
  have hα0 := (hqc (-c)).trans_le hα
  have hβ0 := (hqc (-c)).trans_le hβ
  have hαβ := mul_pos hα0 hβ0
  have hM0 : q^(-2*c) ≤ α*β := by
    have h := mul_le_mul hα hβ (hqc (-c)).le hα0.le
    rwa [← Real.rpow_add hq0,show -c + -c = -2*c by ring] at h
  have hE : ζ*ε ≤ α*β/9 := by
    calc
      _ ≤ q^c*(C*q^(-η)) := mul_le_mul hζq hεq hε (hqc c).le
      _ = (C*q^(3*c-η))*q^(-2*c) := by
        rw [mul_left_comm,← Real.rpow_add hq0, mul_assoc,← Real.rpow_add hq0]
        ring_nf
      _ ≤ (1/9)*q^(-2*c) := mul_le_mul_of_nonneg_right hCq.le (hqc (-2*c)).le
      _ ≤ _ := by nlinarith only [hM0]
  have hF : L*τ ≤ α*β/3 := by
    calc
      _ ≤ q^c*(3*q^(-κ)) := mul_le_mul hLq hτq hτ (hqc c).le
      _ = (3*q^(3*c-κ))*q^(-2*c) := by
        rw [mul_left_comm,← Real.rpow_add hq0,mul_assoc,← Real.rpow_add hq0]
        ring_nf
      _ ≤ (1/3)*q^(-2*c) := mul_le_mul_of_nonneg_right hBq.le (hqc (-2*c)).le
      _ ≤ _ := by nlinarith only [hM0]
  have hS : Real.sqrt (α*β*ζ*ε) ≤ α*β/3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_assoc (α*β)]
    have hx := mul_le_mul_of_nonneg_left hE hαβ.le
    nlinarith only [hx]
  linarith only [hS,hF,hαβ]



/-- Combine the exceptional-direction term with any power-saving
correlation bound of exponent eta ≤ 1/2. -/
theorem eps_power {q c η : ℝ} {n r d : ℕ}
    (hq : 2 ≤ q) (hr : 0 < r) (hd : 1 ≤ d) (hc : c ≤ 1/2) (hη : η ≤ 1/2)
    (hn : (n:ℝ) ≤ q^c) :
    (d:ℝ)*n*q^(r-1)/(q^r-1) + 2*q^(-η) ≤ ((3:ℝ)*d+2)*q^(-η) := by
  have hδ := SemifieldMarkers.PositiveLoss.epsilon_bound hq hr hd hc hn
  have hq1 : 1 ≤ q := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hnon : 0 ≤ ((d:ℝ)-1)/Real.sqrt q := div_nonneg (sub_nonneg.mpr hd') (Real.sqrt_nonneg _)
  have hrp : q^(-(1/2:ℝ)) ≤ q^(-η) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hp := mul_le_mul_of_nonneg_left hrp (show 0 ≤ (3:ℝ)*d by positivity)
  nlinarith only [hδ,hnon,hp]

theorem uniform_diffLoss {q : ℝ} (hq : 1 ≤ q) {j d : ℕ} (hd : j+1 ≤ d) :
    FiniteDifferences.diffLoss q j ≤ 2*q^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1))) := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hExp : min (1/2:ℝ) (1/(2:ℝ)^(d-1)) ≤ 1/(2:ℝ)^j := by
    refine (min_le_right _ _).trans ?_
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (FiniteDifferences.diffLoss_le_rpow hq j).trans ?_
  rw [← Real.rpow_neg_one,← Real.rpow_mul hqp.le,neg_one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hExp)) (by norm_num)

end SemifieldMarkers.ElementaryEndgame
