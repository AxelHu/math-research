import MultiplicativeConvolutions.PolynomialPerturbation

/-! Uniformly invertible signed similarities preserve a lower bound on
the rescaled coefficients of a bounded-degree Taylor polynomial. An
error of the next degree cannot remove the positive-mass witnesses once
the scale is small enough. -/
noncomputable section
namespace MultiplicativeConvolutions.ScaledPolynomialWitness
open Set MeasureTheory
open MultiplicativeConvolutions.PolynomialPerturbation
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem norm_scaled_coefficients (d : J→ℕ) (c lam : J→ℝ) {M : ℕ} {q β : ℝ}
    (hq : 0<q) (hq₁ : q≤1) (hβ : 0<β)
    (hD : ∀ j,d j≤M) (hlam : ∀ j,β≤|lam j|) :
    β*q^M*‖c‖≤‖fun j=> (q^(d j)*lam j)*c j‖ := by
  let a := β*q^M
  let C (j : J) := (q^(d j)*lam j)*c j
  have ha : 0<a := by dsimp [a]; positivity
  change a*‖c‖≤‖C‖
  rw [mul_comm]
  apply (le_div_iff₀ ha).mp
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (le_div_iff₀ ha).mpr
  have hqj : q^M≤q^(d j) := pow_le_pow_of_le_one hq.le hq₁ (hD j)
  have hA : a≤q^(d j)*|lam j| := by
    dsimp [a]
    exact (mul_le_mul_of_nonneg_left hqj hβ.le).trans
      (by rw [mul_comm β]; exact mul_le_mul_of_nonneg_left (hlam j) (by positivity))
  calc
    ‖c j‖*a ≤ ‖c j‖*(q^(d j)*|lam j|) := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = ‖C j‖ := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]; dsimp [C]
      rw [abs_mul,abs_mul,abs_of_pos (pow_pos hq _),mul_comm]
    _ ≤ ‖C‖ := norm_le_pi_norm C j

theorem scaled_remainder_keeps_positive_mass
    (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)] (hμ : ∀ i,(μ i).support.Infinite)
    (d : J→I→₀ℕ) (hd : Function.Injective d) (degree : J→ℕ) (M : ℕ) (hD : ∀ j,degree j≤M)
    {a β L : ℝ} (ha : 0<a) (hβ : 0<β) (hL : 0≤L) :
    ∃ ε k : ℝ,0<ε ∧ 0<k ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ (q : ℝ),0<q → q<ε → ∀ (c lam : J→ℝ),a≤‖c‖ → (∀ j,β≤|lam j|) →
        ∀ f : (I→ℝ)→ℝ,
        (∀ᵐ x ∂Measure.pi μ,|f x-MvPolynomial.eval x (poly d (fun j=>(q^(degree j)*lam j)*c j))|≤L*q^(M+1)) →
        p≤(Measure.pi μ) {x | k*q^M < |f x|} := by
  obtain ⟨t,ht,p,hp,H⟩ := uniform_polynomial_perturbation μ hμ d hd
  let ε := min 1 (t*β*a/(L+1))
  have hε : 0<ε := lt_min one_pos (by positivity)
  refine ⟨ε,t*β*a,hε,by positivity,p,hp,fun q hq hqε c lam hc hlam f hf=>?_⟩
  let C (j : J) := (q^(degree j)*lam j)*c j
  have hq₁ : q≤1 := hqε.le.trans (min_le_left _ _)
  have hBound : β*q^M*a≤‖C‖ :=
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans (norm_scaled_coefficients degree c lam hq hq₁ hβ hD hlam)
  have hPos : 0<‖C‖ := lt_of_lt_of_le (by positivity) hBound
  have hq' : q*(L+1)<t*β*a := (lt_div_iff₀ (by positivity)).mp (hqε.trans_le (min_le_right _ _))
  have hL' : L*q≤t*β*a := by nlinarith only [hq',hq]
  have hThresh : (t*β*a)*q^M≤t*‖C‖ := by
    calc
      _ = t*(β*q^M*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBound ht.le
  have hError : ∀ᵐ x ∂Measure.pi μ,|f x-MvPolynomial.eval x (poly d C)|≤t*‖C‖ := by
    refine hf.mono fun x hx=>hx.trans ?_
    rw [pow_succ,show L*(q^M*q)=(L*q)*q^M by ring]
    exact (mul_le_mul_of_nonneg_right hL' (by positivity)).trans hThresh
  exact (H C hPos f hError).trans (measure_mono fun x hx=>lt_of_le_of_lt hThresh hx)


end MultiplicativeConvolutions.ScaledPolynomialWitness
