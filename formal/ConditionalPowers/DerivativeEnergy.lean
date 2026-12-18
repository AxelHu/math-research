import ConditionalPowers.ParametricWave
import Mathlib.Algebra.Order.Chebyshev

/-! Polynomial derivative weights can depend on frequency through
bounded coefficients. They are expanded before the Gaussian estimate,
which must be applied to source-only weights. -/
noncomputable section
namespace ConditionalPowers.DerivativeEnergy
open MeasureTheory GaussianPairs ObservedGaussian Metric Set
open scoped ENNReal NNReal BigOperators

variable {X V I : Type*} [MeasurableSpace X] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def monomial (b : I → X → ℂ) {n : ℕ} (p : Fin n → I) (x : X) :=
  ∏ j, b (p j) x

omit [Fintype I] [MeasurableSpace X] in
theorem monomial_bound {n : ℕ} (b : I → X → ℂ) (h : ∀ i x, ‖b i x‖≤1)
    (p : Fin n→I) (x : X) : ‖monomial b p x‖≤1 := by
  simp only [monomial,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)

omit [Fintype I] in
theorem monomial_measurable {n : ℕ} (b : I → X → ℂ) (h : ∀ i, Measurable (b i))
    (p : Fin n→I) : Measurable (monomial b p) := by
  exact Finset.measurable_prod _ (fun _ _ => h _)

omit [FiniteDimensional ℝ V] in
theorem expanded_transform (μ : Measure X) [IsFiniteMeasure μ] (P : X→V)
    (hP : Measurable P) (b : I→X→ℂ) (hb : ∀ i, Measurable (b i)) (hB : ∀ i x, ‖b i x‖≤1)
    (c : I→ℂ) (n : ℕ) (ξ : V) :
    observedTransform μ P (fun x => (∑ i, c i*b i x)^n) ξ =
      ∑ p : Fin n→I, (∏ j,c (p j))*observedTransform μ P (monomial b p) ξ := by
  classical
  have exp (x : X) : (∑ i, c i*b i x)^n =
      ∑ p : Fin n→I, (∏ j,c (p j))*monomial b p x := by
    rw [Finset.sum_pow']
    simp only [Fintype.piFinset_univ,monomial,Finset.prod_mul_distrib]
  unfold observedTransform
  simp_rw [exp,Finset.sum_mul]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [mul_assoc]
    exact integral_const_mul (μ:=μ) (∏ j,c (p j)) (fun x => monomial b p x * wave ξ (P x))
  · intro p hp
    have hw : Measurable (fun x => wave ξ (P x)) :=
      ((show Continuous (fun y : V => wave ξ y) by unfold wave; fun_prop).measurable.comp hP)
    have hI : Integrable (fun x => monomial b p x*wave ξ (P x)) μ :=
      Integrable.of_bound ((monomial_measurable b hb p).mul hw).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by simpa only [norm_mul,wave_norm,mul_one] using monomial_bound b hB p x)
    simpa only [mul_assoc] using hI.const_mul (∏ j,c (p j))

theorem coordinate_energy (μ : Measure X) [IsFiniteMeasure μ]
    (P : X→V) (hP : Measurable P) (b : I→X→ℂ) (hb : ∀ i, Measurable (b i))
    (hB : ∀ i x, ‖b i x‖≤1)
    (c : I→V→ℂ) (S : Set V) (hS : MeasurableSet S)
    (D : ℝ) (hC : ∀ i ξ, ξ∈S → ‖c i ξ‖≤D)
    (n : ℕ) (A : ℝ≥0∞)
    (hA : ∀ (f : X→ℂ), Measurable f → (∀ x, ‖f x‖≤1) →
      (∫⁻ ξ in S, ENNReal.ofReal (‖observedTransform μ P f ξ‖^2))≤A) :
    (∫⁻ ξ in S, ENNReal.ofReal (‖observedTransform μ P
      (fun x => (∑ i,c i ξ*b i x)^n) ξ‖^2)) ≤
      (Fintype.card (Fin n→I) : ℝ≥0∞)^2 * ENNReal.ofReal (D^(2*n))*A := by
  classical
  let T := Fin n→I
  let W (p : T) (ξ : V) := ‖observedTransform μ P (monomial b p) ξ‖
  let m : ℝ := Fintype.card T
  let K := ENNReal.ofReal (m*(D^n)^2)
  have hm (p : T) : Measurable (fun ξ => ENNReal.ofReal ((W p ξ)^2)) :=
    ENNReal.measurable_ofReal.comp
      ((observed_transform_measurable μ P hP _ (monomial_measurable b hb p)).measurable.norm.pow_const 2)
  calc
    _ ≤ ∫⁻ ξ in S,K*(∑ p : T,ENNReal.ofReal ((W p ξ)^2)) := by
      apply setLIntegral_mono' hS
      intro ξ hξ
      have hc (p : T) : ‖∏ j,c (p j) ξ‖≤D^n := by
        rw [norm_prod]
        simpa using Finset.prod_le_prod (s:=Finset.univ) (f := fun j : Fin n => ‖c (p j) ξ‖)
          (g := fun _ => D) (fun _ _ => norm_nonneg _) (fun j _ => hC (p j) ξ hξ)
      rw [expanded_transform μ P hP b hb hB (fun i => c i ξ) n ξ]
      have h₁ : ‖∑ p : T, (∏ j,c (p j) ξ)*observedTransform μ P (monomial b p) ξ‖ ≤
          D^n*(∑ p : T, W p ξ) := by
        rw [Finset.mul_sum]
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum (fun p _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hc p) (norm_nonneg _))
      have h₂ : (∑ p : T,W p ξ)^2≤m*(∑ p : T,(W p ξ)^2) := by
        simpa only [m,Finset.card_univ] using (sq_sum_le_card_mul_sum_sq
          (s:=Finset.univ) (f:=fun p : T => W p ξ))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← ENNReal.ofReal_mul (by positivity : 0≤m*(D^n)^2)]
      apply ENNReal.ofReal_le_ofReal
      apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (D^n))]
    _ = K * ∑ p : T,∫⁻ ξ in S,ENNReal.ofReal ((W p ξ)^2) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun p _ => hm p)),
        lintegral_finset_sum _ (fun p _ => hm p)]
    _ ≤ K * ∑ _ : T,A := by
      gcongr with p hp
      exact hA _ (monomial_measurable b hb p) (monomial_bound b hB p)
    _ = _ := by
      dsimp only [K]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        show (D^n)^2 = D^(2*n) from by rw [← pow_mul,mul_comm],
        ENNReal.ofReal_mul (show 0≤m by positivity)]
      simp only [m,T,ENNReal.ofReal_natCast]
      ring

end ConditionalPowers.DerivativeEnergy
