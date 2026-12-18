import ConditionalPowers.MeasureOperator
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Quantitative conversion of the high moment to the weighted
L² operator norm, with the precise exponent loss in the paper. -/
noncomputable section
namespace ConditionalPowers.OperatorDecay

open MeasureTheory MeasureOperator
open scoped ENNReal
variable {I Y : Type*} [Fintype I] [MeasurableSpace Y]

def sigma (p : I → ℝ) (f : I → ℂ) := ∑ i, p i*‖f i‖^2

omit [MeasurableSpace Y] in
theorem applyKernel_cmul (p : I → ℝ) (K : Y → I → ℂ) (f : I → ℂ) (z : ℂ) (y : Y) :
    applyKernel p K (fun i => z*f i) y = z*applyKernel p K f y := by
  unfold applyKernel
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_cmul (ν : Measure Y) (p : I → ℝ) (K : Y → I → ℂ) (f : I → ℂ)
    {a : ℝ} (ha : 0≤a) :
    (∫ y, ‖applyKernel p K (fun i => (a:ℂ)*f i) y‖^2 ∂ν) =
      a^2*(∫ y, ‖applyKernel p K f y‖^2 ∂ν) := by
  simp_rw [applyKernel_cmul,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg ha]
  exact integral_const_mul _ _

theorem sigma_cmul (p : I → ℝ) (f : I → ℂ) {a : ℝ} (ha : 0≤a) :
    sigma p (fun i => (a:ℂ)*f i) = a^2*sigma p f := by
  unfold sigma
  rw [Finset.mul_sum]
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg ha]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bound_homogeneous (ν : Measure Y) (p : I → ℝ) (K : Y → I → ℂ)
    (hp : ∀ i,0≤p i) {q : ℝ}
    (h : ∀ f, sigma p f ≤ 1 → (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ q)
    (f : I → ℂ) : (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ q*sigma p f := by
  have hnn : ∀ i : I, 0 ≤ p i*‖f i‖^2 := fun i => mul_nonneg (hp i) (sq_nonneg _)
  have hp' : 0≤sigma p f := Finset.sum_nonneg fun i _ => hnn i
  by_cases h0 : sigma p f = 0
  · have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h0
    have hz (y : Y) : applyKernel p K f y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases mul_eq_zero.mp (ht i (Finset.mem_univ i)) with hi|hi
      · simp [hi]
      · have hf : f i=0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
        simp [hf]
    simp [hz,h0]
  · let b := (Real.sqrt (sigma p f))⁻¹
    have hb : 0<b := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne hp' (Ne.symm h0)))
    have hs : b^2*sigma p f=1 := by
      dsimp [b]
      rw [inv_pow,Real.sq_sqrt hp',inv_mul_cancel₀ h0]
    have hN : sigma p (fun i => (b:ℂ)*f i) ≤ 1 := by rw [sigma_cmul p f hb.le,hs]
    have hT := h _ hN
    rw [integral_cmul ν p K f hb.le] at hT
    have H : b^2*(∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ b^2*(q*sigma p f) := by
      calc
        b^2*(∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ q := hT
        _ = b^2*(q*sigma p f) := by
          calc
            q = q*(b^2*sigma p f) := by rw [hs,mul_one]
            _ = _ := by ring
    exact (mul_le_mul_iff_right₀ (by positivity : 0<b^2)).mp H

theorem operator_from_moment (ν : Measure Y) [IsFiniteMeasure ν] (hν : ν Set.univ ≤ 1)
    (p : I → ℝ) (K : Y → I → ℂ) (hp : ∀ i,0≤p i)
    (hm : ∀ i, Measurable (fun y=>K y i)) (hK : ∀ y i, ‖K y i‖≤1)
    {n : ℕ} (hn : 1≤n) {a : ℝ} (ha : 0<a)
    (hMom : ∀ f : I → ℂ, (∀ i, ‖f i‖≤1) →
      (∫ y, ‖(applyKernel p K f y)^n‖^2 ∂ν) ≤ (a^4)^n)
    (f : I → ℂ) :
    (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ 4*a^2*sigma p f := by
  apply bound_homogeneous ν p K hp _ f
  intro g hg
  apply kernel_l2_measure ν hν p K hp hm hK ha _ g hg
  intro h hh
  let F (i : I) := (a:ℂ)*h i
  have hF i : ‖F i‖≤1 := by
    rw [show F i = (a:ℂ)*h i from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hh i) ha.le).trans_eq (mul_inv_cancel₀ ha.ne')
  have ha4 : 0≤a^4 := by positivity
  have hB := kernel_l2_of_power_bound ν hν p K hp hm hK F hn ha4 (hMom F hF)
  rw [show F = fun i => (a:ℂ)*h i from rfl,integral_cmul ν p K h ha.le] at hB
  apply (mul_le_mul_iff_right₀ (by positivity : 0<a^2)).mp
  convert hB using 1; ring

theorem operator_from_decay (ν : Measure Y) [IsFiniteMeasure ν] (hν : ν Set.univ ≤ 1)
    (p : I → ℝ) (K : Y → I → ℂ) (hp : ∀ i,0≤p i)
    (hm : ∀ i, Measurable (fun y=>K y i)) (hK : ∀ y i, ‖K y i‖≤1)
    {n : ℕ} (hn : 1≤n) {M C : ℝ} (hM : 0<M) (hC : 0<C) (δ : ℝ)
    (hMom : ∀ f : I → ℂ, (∀ i, ‖f i‖≤1) →
      (∫ y, ‖(applyKernel p K f y)^n‖^2 ∂ν) ≤ C*M^(-δ))
    (f : I → ℂ) :
    (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤
      (4*C^(1/(2*(n:ℝ)))) * M^(-δ/(2*(n:ℝ))) * sigma p f := by
  let a := C^(1/(4*(n:ℝ))) * M^(-δ/(4*(n:ℝ)))
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have ha : 0<a := by positivity
  have h4 : (a^4)^n = C*M^(-δ) := by
    dsimp [a]
    rw [mul_pow,mul_pow]
    repeat rw [← Real.rpow_natCast]
    repeat rw [← Real.rpow_mul (by positivity)]
    simp only [Nat.cast_ofNat]
    rw [show 1/(4*(n:ℝ))*(4*n)=1 by field_simp,
      show -δ/(4*(n:ℝ))*(4*n)= -δ by field_simp,Real.rpow_one]
  have h2 : a^2 = C^(1/(2*(n:ℝ)))*M^(-δ/(2*(n:ℝ))) := by
    dsimp [a]
    rw [mul_pow, ← Real.rpow_natCast (C^(1/(4*(n:ℝ)))) 2,
      ← Real.rpow_natCast (M^(-δ/(4*(n:ℝ)))) 2,
      ← Real.rpow_mul hC.le,← Real.rpow_mul hM.le]
    simp only [Nat.cast_ofNat]
    rw [show 1/(4*(n:ℝ))*2=1/(2*(n:ℝ)) by ring,
      show -δ/(4*(n:ℝ))*2= -δ/(2*(n:ℝ)) by ring]
  have h := operator_from_moment ν hν p K hp hm hK hn ha
    (fun g hg => h4.symm ▸ hMom g hg) f
  rw [h2] at h
  simpa only [mul_assoc] using h

end ConditionalPowers.OperatorDecay
