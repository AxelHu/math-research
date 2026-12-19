import MultiplicativeConvolutions.UniformPolynomialWitness
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Apply the compactness witness to the coefficient sphere of a fixed
finite list of distinct monomials, and retain positive witness mass
after a uniformly smaller Taylor remainder. -/
noncomputable section
namespace MultiplicativeConvolutions.PolynomialPerturbation
open Set Metric MeasureTheory Finset
open MultiplicativeConvolutions.UniformPolynomialWitness
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J]

def poly (d : J→I→₀ℕ) (c : J→ℝ) : MvPolynomial I ℝ :=
  ∑ j, MvPolynomial.monomial (d j) (c j)

omit [Fintype I] in
theorem coeff_poly (d : J→I→₀ℕ) (hd : Function.Injective d) (c : J→ℝ) (j : J) :
    (poly d c).coeff (d j)=c j := by
  classical
  simp only [poly,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro k _ hkj
    exact if_neg (fun eq=>hkj (hd eq))

omit [Fintype I] in
theorem poly_neq_zero_of_coeff_norm (d : J→I→₀ℕ) (hd : Function.Injective d)
    (c : J→ℝ) (hc : 0<‖c‖) : poly d c≠0 := by
  intro h
  have z : c=0 := funext fun j=>by rw [←coeff_poly d hd c j,h]; simp
  simp [z] at hc

omit [Fintype I] in
theorem continuous_poly_eval (d : J→I→₀ℕ) :
    Continuous (fun a : (J→ℝ)×(I→ℝ) => MvPolynomial.eval a.2 (poly d a.1)) := by
  classical
  simp only [poly,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]
  refine continuous_finset_sum _ fun j _=>?_
  apply ((continuous_apply j).comp continuous_fst).mul
  refine continuous_finset_prod _ fun i _=>?_
  exact (((continuous_apply i).comp continuous_snd).pow (d j i))

theorem uniform_unit_polynomial_mass (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (hμ : ∀ i,(μ i).support.Infinite) (d : J→I→₀ℕ) (hd : Function.Injective d) :
    ∃ t : ℝ,0<t ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ c : J→ℝ, ‖c‖=1 → p≤(Measure.pi μ) {x | t < |MvPolynomial.eval x (poly d c)|} := by
  have hN : ∀ c∈Metric.sphere (0:J→ℝ) 1,poly d c≠0 := fun c hc=>
    poly_neq_zero_of_coeff_norm d hd c (by rcases (show ‖c‖=1 by simpa using hc) with h; rw [h]; norm_num)
  obtain ⟨t,ht,p,hp,H⟩ := uniform_polynomial_mass μ hμ (Metric.sphere (0:J→ℝ) 1)
    (isCompact_sphere _ _) (poly d) (continuous_poly_eval d) hN
  exact ⟨t,ht,p,hp,fun c hc=>H c (by simpa using hc)⟩

omit [Fintype I] in
theorem eval_poly_scale (d : J→I→₀ℕ) (c : J→ℝ) (a : ℝ) (x : I→ℝ) :
    MvPolynomial.eval x (poly d (a • c))=a*MvPolynomial.eval x (poly d c) := by
  classical
  simp only [poly,map_sum,MvPolynomial.eval_monomial,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem uniform_polynomial_perturbation (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (hμ : ∀ i,(μ i).support.Infinite) (d : J→I→₀ℕ) (hd : Function.Injective d) :
    ∃ t : ℝ,0<t ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ (c : J→ℝ), 0<‖c‖ → ∀ (f : (I→ℝ)→ℝ),
        (∀ᵐ x ∂Measure.pi μ,|f x-MvPolynomial.eval x (poly d c)|≤t*‖c‖) →
        p≤(Measure.pi μ) {x | t*‖c‖ < |f x|} := by
  obtain ⟨δ,hδ,p,hp,H⟩ := uniform_unit_polynomial_mass μ hμ d hd
  refine ⟨δ/2,half_pos hδ,p,hp,fun c hc f hf=>?_⟩
  let b : J→ℝ := ‖c‖⁻¹ • c
  have hb : ‖b‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_cancel₀ hc.ne']
  refine (H b hb).trans (measure_mono_ae (hf.mono fun x hErr hX=>?_))
  have scale : MvPolynomial.eval x (poly d b)=‖c‖⁻¹*MvPolynomial.eval x (poly d c) := eval_poly_scale d c _ x
  have hx : δ*‖c‖ < |MvPolynomial.eval x (poly d c)| := by
    have T : δ < |MvPolynomial.eval x (poly d b)| := hX
    rw [scale,abs_mul,abs_of_pos (inv_pos.mpr hc),←div_eq_inv_mul] at T
    exact (lt_div_iff₀ hc).mp T
  have hTriangle : |MvPolynomial.eval x (poly d c)|≤|f x|+|f x-MvPolynomial.eval x (poly d c)| := by
    have e : MvPolynomial.eval x (poly d c)=f x+(-(f x-MvPolynomial.eval x (poly d c))) := by ring
    conv_lhs => rw [e]
    simpa only [abs_neg] using abs_add_le (f x) (-(f x-MvPolynomial.eval x (poly d c)))
  change δ/2*‖c‖ < |f x|
  nlinarith only [hx,hTriangle,hErr]


end MultiplicativeConvolutions.PolynomialPerturbation
