import ConditionalPowers.GaussianPower

/-! A finite law's genuine ball mass, bounded by a Fourier integral
of its characteristic function with a positive Gaussian multiplier.
No density or continuum approximation of the prefix law is assumed. -/
noncomputable section
namespace ConditionalPowers.CopySmallBall
open MeasureTheory Metric GaussianPairs GaussianMajorant GaussianPower
open scoped RealInnerProductSpace ComplexConjugate ENNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_sum_far_center (p : I→ℝ) (Z : I→V) (ξ y : V) :
    (∑ i,(p i:ℂ)*(wave ξ (Z i)*conj (wave ξ y))) =
      (∑ i,(p i:ℂ)*wave ξ (Z i))*conj (wave ξ y) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gaussian_ball_bound (p : I→ℝ) (hp : ∀ i,0≤p i) (Z : I→V)
    (y : V) {b r : ℝ} (hb : 0<b) :
    (∑ i with dist (Z i) y≤r,p i) ≤
      (Real.exp (Real.pi^2*r^2/b)/strength b (Module.finrank ℝ V))*
        (∫ ξ, ‖∑ i,(p i:ℂ)*wave ξ (Z i)‖ ∂weightedVolume b) := by
  classical
  let A := strength b (Module.finrank ℝ V)
  let c := Real.exp (Real.pi^2*r^2/b)
  have hA : 0<A := by unfold A strength; positivity
  have hc : 0≤c := (Real.exp_pos _).le
  have hPt (i : I) (hi : Z i∈closedBall y r) : 1≤(c/A)*kernel b (Z i) y := by
    have hD : dist (Z i) y≤r := mem_closedBall.mp hi
    have hs := pow_le_pow_left₀ dist_nonneg hD 2
    have h : 0≤Real.pi^2*r^2/b+ -(Real.pi^2*dist (Z i) y^2/b) := by
      have := mul_le_mul_of_nonneg_left hs (sq_nonneg Real.pi)
      linarith only [div_le_div_of_nonneg_right this hb.le]
    have hex := Real.exp_le_exp.mpr h
    rw [Real.exp_zero,Real.exp_add] at hex
    change 1≤c/A*(A*Real.exp (-Real.pi^2*dist (Z i) y^2/b))
    rw [show -Real.pi^2*dist (Z i) y^2/b= -(Real.pi^2*dist (Z i) y^2/b) by ring]
    rw [← mul_assoc,show c/A*A=c by field_simp]
    exact hex
  have hg (i : I) : Integrable (fun ξ => (p i:ℂ)*(wave ξ (Z i)*conj (wave ξ y))) (weightedVolume b) :=
    (integrable_pair hb (Z i) y).const_mul _
  have hInt :
      (∫ ξ, ∑ i,(p i:ℂ)*(wave ξ (Z i)*conj (wave ξ y)) ∂weightedVolume b) =
        ((∑ i,p i*kernel b (Z i) y : ℝ):ℂ) := by
    rw [integral_finset_sum _ (fun i _=>hg i)]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.ofReal_mul]
    calc
      _ = (p i:ℂ)*(∫ ξ, wave ξ (Z i)*conj (wave ξ y) ∂weightedVolume b) :=
        integral_const_mul (p i:ℂ) (fun ξ=>wave ξ (Z i)*conj (wave ξ y))
      _ = _ := by
        rw [integral_wave_pair]
        change (p i:ℂ)*(𝓕 (fun ξ : V=>(weight b ξ:ℂ)) (Z i-y))=_
        rw [fourier_weight_eq_kernel hb]
  have he := norm_integral_le_integral_norm
    (μ := (weightedVolume b : Measure V))
    (fun ξ=>∑ i,(p i:ℂ)*(wave ξ (Z i)*conj (wave ξ y)))
  rw [hInt,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun i _=>
    mul_nonneg (hp i) (kernel_nonneg hb _ _))] at he
  have hN (ξ : V) : ‖∑ i,(p i:ℂ)*(wave ξ (Z i)*conj (wave ξ y))‖ =
      ‖∑ i,(p i:ℂ)*wave ξ (Z i)‖ := by
    rw [wave_sum_far_center,norm_mul,Complex.norm_conj,wave_norm,mul_one]
  simp_rw [hN] at he
  calc
    _ ≤ ∑ i with dist (Z i) y≤r,(c/A)*(p i*kernel b (Z i) y) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (hPt i (mem_closedBall.mpr (Finset.mem_filter.mp hi).2)) (hp i)
      nlinarith only [h]
    _ ≤ ∑ i,(c/A)*(p i*kernel b (Z i) y) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun i _ _=>mul_nonneg (div_nonneg hc hA.le) (mul_nonneg (hp i) (kernel_nonneg hb _ _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left he (div_nonneg hc hA.le)

end ConditionalPowers.CopySmallBall
