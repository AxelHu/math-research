import PeakFlat.Barrier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The original small-ball recursion, once paired with the actual
central, defect, and tail estimates, gives an exponent with only a
linear loss in the signed-window defect. -/
noncomputable section
namespace PeakFlat.GeometricSmallBall
open Filter Topology

variable {X : Type*} (T : (X→ℝ)→ₗ[ℝ] (X→ℝ))

theorem pow_radius_exact
    {ρ : ℝ} (hρ : 0<ρ) (d : ℕ) (F : ℝ→X→ℝ)
    (hRec : ∀ r,0≤r → F (ρ*r)=(ρ^d) • T (F r)) :
    ∀ n : ℕ, F (ρ^n)=(ρ^(d*n)) • T^[n] (F 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',hRec _ (pow_nonneg hρ.le _),ih,map_smul,smul_smul,
      Function.iterate_succ_apply',Nat.mul_succ,pow_add,mul_comm (ρ^d)]

theorem geometric_probability_barrier
    (pos : Monotone T) {ρ : ℝ} (hρ : 0<ρ) (d : ℕ) (F : ℝ→X→ℝ)
    (hRec : ∀ r,0≤r → F (ρ*r)=(ρ^d) • T (F r))
    (h g : X→ℝ) {ε B D C : ℝ} (hε : 0≤ε) (hε₁ : ε≤1)
    (hB : 0≤B) (hC : 0≤C)
    (hh : ∀ x,0≤h x) (hh₁ : ∀ x,h x≤1)
    (hInit : ∀ x,F 1 x≤B*h x) (hMax : ∀ x,g x≤D)
    (hLow : ∃ U≥0,∀ x,-U*h x≤g x)
    (hErr : ∀ x,|T g x-g x|≤ε*h x)
    (hSplit : ∀ x,(0≤g x ∧ h x+4*T h x≤C*g x) ∨ T h x≤h x/4) :
    ∀ n x,F (ρ^n) x ≤ B*(1+2*C*(D+4))*(ρ^d*(1+C*ε))^n := by
  let G := PeakFlat.guard h g ε
  obtain ⟨hG,hTG,hTh⟩ := PeakFlat.barrier T pos h g hε hC hh hLow hErr hSplit
  have hG₀ (x : X) : 0≤G x := (mul_nonneg (by positivity) (hh x)).trans (hG x)
  have hG₁ (x : X) : G x≤D+4 := by
    change g x+4*ε*h x≤D+4
    have H := mul_le_mul hε₁ (hh₁ x) (hh x) zero_le_one
    nlinarith only [hMax x,H]
  have hL : 1≤1+C*ε := le_add_of_nonneg_right (mul_nonneg hC hε)
  have h₀ : F 1≤B • h := hInit
  intro n x
  have H := pos.iterate n h₀ x
  have H' := (PeakFlat.grow T pos h G hC hL hh hG₀ hTG hTh n).2 x
  let U := T^n
  have hPow : ∀ f,U f=T^[n] f := fun f=>Module.End.pow_apply T n f
  rw [←hPow (B • h),map_smul,Pi.smul_apply,smul_eq_mul,hPow] at H
  rw [pow_radius_exact T hρ d F hRec n,Pi.smul_apply,smul_eq_mul,mul_pow,pow_mul]
  have hUniform : h x+2*C*G x≤1+2*C*(D+4) :=
    add_le_add (hh₁ x) (mul_le_mul_of_nonneg_left (hG₁ x) (by positivity))
  have hUp := (H.trans (mul_le_mul_of_nonneg_left
    (H'.trans (mul_le_mul_of_nonneg_left hUniform (pow_nonneg (zero_le_one.trans hL) _))) hB))
  exact (mul_le_mul_of_nonneg_left hUp (pow_nonneg (pow_nonneg hρ.le d) n)).trans_eq (by ring)

omit T in
theorem radius_bracket {ρ r : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hr : 0<r) (hr₁ : r≤1) :
    ∃ n : ℕ,ρ^(n+1)≤r ∧ r≤ρ^n := by
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁
  have he : ∃ n : ℕ,ρ^(n+1)≤r := by
    obtain ⟨n,hn⟩ := (H.eventually_lt_const hr).exists
    have hpow : ρ^(n+1)≤ρ^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ.le n) hρ₁.le
    exact ⟨n,hpow.trans hn.le⟩
  let n := Nat.find he
  refine ⟨n,Nat.find_spec he,?_⟩
  cases hN : n with
  | zero => simpa only [pow_zero] using hr₁
  | succ m =>
    have hm : m<Nat.find he := by change m<n; omega
    exact (lt_of_not_ge (Nat.find_min he hm)).le

omit T in
theorem geometric_to_all_radii
    {ρ A α : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hA : 0≤A) (hα : 0≤α)
    (F : ℝ→X→ℝ) (hM : Monotone F)
    (hGeo : ∀ n x,F (ρ^n) x≤A*(ρ^n)^α) :
    ∀ r ∈ Set.Ioc (0:ℝ) 1,∀ x,F r x≤(A*(ρ⁻¹)^α)*r^α := by
  intro r hr x
  obtain ⟨n,hlo,hhi⟩ := radius_bracket hρ hρ₁ hr.1 hr.2
  have hNorm : ρ^n≤ρ⁻¹*r := by
    apply (le_inv_mul_iff₀ hρ).mpr
    simpa only [pow_succ'] using hlo
  calc
    _ ≤ F (ρ^n) x := hM hhi x
    _ ≤ A*(ρ^n)^α := hGeo n x
    _ ≤ A*(ρ⁻¹*r)^α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hρ.le _) hNorm hα) hA
    _ = _ := by rw [Real.mul_rpow (inv_nonneg.mpr hρ.le) hr.1.le,mul_assoc]

omit T in
theorem geometric_loss_linear_in_defect {ρ e C : ℝ}
    (hρ : 0<ρ) (hρ₁ : ρ<1) (he : 0≤e) (hC : 0≤C) (d n : ℕ) :
    (ρ^d*(1+C*e))^n ≤ (ρ^n)^((d:ℝ)-(C/(-Real.log ρ))*e) := by
  have hlog : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ₁).ne
  have hL : 0<1+C*e := by positivity
  have hRate : Real.log (1+C*e) ≤ C*e := by
    linarith only [Real.log_le_sub_one_of_pos hL]
  rw [←Real.rpow_natCast (ρ^d*(1+C*e)),Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (pow_pos hρ n),Real.exp_le_exp,Real.log_pow,
    Real.log_mul (pow_ne_zero _ hρ.ne') hL.ne',Real.log_pow]
  have hExact : (d:ℝ)*Real.log ρ+C*e=
      Real.log ρ*((d:ℝ)-(C/(-Real.log ρ))*e)  := by field_simp [hlog]; ring
  calc
    _ ≤ ((d:ℝ)*Real.log ρ+C*e)*(n:ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hRate) (Nat.cast_nonneg _)
    _ = _ := by rw [hExact]; ring

#print axioms geometric_probability_barrier
#print axioms geometric_to_all_radii
#print axioms geometric_loss_linear_in_defect
end PeakFlat.GeometricSmallBall
