import PeakFlat.QuantitativeBlockRank
import Mathlib.Analysis.SpecificLimits.Normed

/-! Choose one linear block width that controls both geometric
clock errors compared with the exponentially small convolution
peak. The factor of m for independent copies is retained. -/
noncomputable section
namespace PeakFlat.LinearClockWidth
open Filter Topology

theorem exponential_width_choice {C : ℝ} (hC : 0≤C) {ρ θ : ℝ}
    (hρ : 0≤ρ) (hρ₁ : ρ<1) (hθ : 0<θ) :
    ∃ A : ℕ,0<A ∧ ∀ᶠ m : ℕ in atTop,(m:ℝ)*C*ρ^(A*m)≤θ^m := by
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁
  obtain ⟨A,hA,hAr⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hT.eventually_lt_const (half_pos hθ))).exists
  refine ⟨A,by omega,?_⟩
  have hB := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul C
  simp only [pow_one,mul_zero] at hB
  filter_upwards [hB.eventually_lt_const (zero_lt_one : (0:ℝ)<1)] with m hm
  have h₁ := pow_le_pow_left₀ (pow_nonneg hρ _) hAr.le m
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤(m:ℝ)*C by positivity)
  rw [←pow_mul] at h₂
  have H : C*((m:ℝ)*(1/2:ℝ)^m)*θ^m≤θ^m :=
    mul_le_of_le_one_left (pow_nonneg hθ.le _) hm.le
  refine h₂.trans ?_
  rw [show θ/2=1/2*θ by ring,mul_pow]
  linarith only [H,show (m:ℝ)*C*((1/2:ℝ)^m*θ^m)=C*((m:ℝ)*(1/2:ℝ)^m)*θ^m by ring]

theorem linear_clock_width_both_errors (D : ℕ) (hD : 0<D)
    {C M q γ θ : ℝ} (hC : 0≤C) (hM : 0≤M) (hq : 0≤q) (hq₁ : q<1)
    (hγ : 0≤γ) (hγ₁ : γ<1) (hθ : 0<θ) :
    ∃ L : ℕ,0<L ∧ ∀ᶠ m : ℕ in atTop,
      let r := L*m
      (m:ℝ)*(M*γ^(r/D))≤θ^m/4 ∧
        (m:ℝ)*C*(2*(q^(2*r+2)/(1-q)))≤θ^m/12 := by
  let P := 4*M+24*C/(1-q)
  have hQ : 0<1-q := sub_pos.mpr hq₁
  have hP : 0≤P := add_nonneg (mul_nonneg (by norm_num) hM)
    (div_nonneg (mul_nonneg (by norm_num) hC) hQ.le)
  let ρ := max q γ
  have hρ : 0≤ρ := hq.trans (le_max_left _ _)
  have hρ₁ : ρ<1 := max_lt hq₁ hγ₁
  obtain ⟨A,hA,H⟩ := exponential_width_choice hP hρ hρ₁ hθ
  refine ⟨D*A,Nat.mul_pos hD hA,H.mono ?_⟩
  intro m hm r
  rw [mul_assoc] at hm
  have hr : r=D*(A*m) := by simp only [r,Nat.mul_assoc]
  have hDiv : r/D=A*m := by rw [hr,Nat.mul_div_cancel_left _ hD]
  have hLe : A*m≤2*r+2 := by
    have HH := Nat.mul_le_mul_right (A*m) (show 1≤D by omega)
    simp only [Nat.one_mul,←hr] at HH
    omega
  have hP₁ : 4*M≤P := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) hC) hQ.le)
  have hP₂ : 24*C/(1-q)≤P := le_add_of_nonneg_left (mul_nonneg (by norm_num) hM)
  have hG : γ^(r/D)≤ρ^(A*m) := by
    rw [hDiv]
    exact pow_le_pow_left₀ hγ (le_max_right _ _) _
  have hQ' : q^(2*r+2)≤ρ^(A*m) := (pow_le_pow_of_le_one hq hq₁.le hLe).trans
    (pow_le_pow_left₀ hq (le_max_left _ _) _)
  have H₁ := mul_le_mul hP₁ hG (pow_nonneg hγ _) hP
  have H₂ := mul_le_mul hP₂ hQ' (pow_nonneg hq _) hP
  constructor
  · have H := (mul_le_mul_of_nonneg_left H₁ (Nat.cast_nonneg m)).trans hm
    nlinarith only [H]
  · have H := (mul_le_mul_of_nonneg_left H₂ (Nat.cast_nonneg m)).trans hm
    have e : (m:ℝ)*(24*C/(1-q)*q^(2*r+2))=(m:ℝ)*C*(2*(q^(2*r+2)/(1-q)))*12 := by ring
    rw [e] at H
    linarith only [H]

#print axioms linear_clock_width_both_errors
end PeakFlat.LinearClockWidth
