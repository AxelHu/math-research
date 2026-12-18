import ConditionalPowers.CutDirectional
import ConditionalPowers.DirectionalCoefficientEnergy

/-! From uniformly bounded directional observation energies to
the Fourier coefficients of the actual multivariable cutoff. -/
noncomputable section
namespace ConditionalPowers.CutBandEnergy
open MeasureTheory Set Metric ObservedGaussian ActualDerivativeBand
  CutAmplitude CutDirectional DirectionalIBP DirectionalCoefficientEnergy
open scoped ENNReal NNReal FourierTransform
variable {X V W I : Type*} [MeasurableSpace X] [Fintype I]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem repeated_support (m : W) (k : ℕ) (g : SchwartzMap W ℂ) :
    tsupport (repeated m k g : W→ℂ) ⊆ tsupport (g : W→ℂ) := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact (SchwartzMap.tsupport_lineDerivOp_subset m _).trans ih

theorem cut_support (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (ξ : V) (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R) (χ : SchwartzMap W ℂ)
    (hχ : HasCompactSupport (χ : W→ℂ)) :
    tsupport (cutSchwartz μ P hP T ξ hT R hTb χ hχ : W→ℂ) ⊆ tsupport (χ : W→ℂ) :=
  tsupport_mul_subset_left

def cutoffFactor (χ : SchwartzMap W ℂ) (k j : ℕ) : ℝ :=
  (k.choose j : ℝ) * SchwartzMap.seminorm ℝ 0 j χ

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem cutoffFactor_nonneg (χ : SchwartzMap W ℂ) (k j : ℕ) : 0≤cutoffFactor χ k j :=
  mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

theorem cut_pointwise_bound (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (ξ : V) (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (m u : W) (hm : ‖m‖≤1) (n : ℕ) :
    ‖repeated m n (cutSchwartz μ P hP T ξ hT R hTb χ hχ) u‖^2 ≤
      (n+1:ℝ) * ∑ j∈Finset.range (n+1), (cutoffFactor χ n j)^2 *
        ‖observedDeriv μ P T m (n-j) u ξ‖^2 := by
  rw [cut_derivative_formula]
  let E (j : ℕ) := cutoffFactor χ n j * ‖observedDeriv μ P T m (n-j) u ξ‖
  have hN : ‖∑ j∈Finset.range (n+1), n.choose j * repeated m j χ u *
        observedDeriv μ P T m (n-j) u ξ‖≤∑ j∈Finset.range (n+1), E j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cutoff_deriv_bound χ m u hm j) (by positivity)) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans ?_
  simpa only [E,mul_pow,Finset.card_range,Nat.cast_add,Nat.cast_one] using
    (sq_sum_le_card_mul_sum_sq (s:=Finset.range (n+1)) (f:=E))

theorem cut_deriv_joint_measurable (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (hT : Measurable (fun p : W × X => T p.2 p.1))
    (hT' : ∀ ξ, Measurable (fun x => (T x).adjoint ξ))
    (R : V→ℝ) (hTb : ∀ ξ x, ‖(T x).adjoint ξ‖≤R ξ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (m : W) (B : ℝ) (hB : ∀ x, ‖T x m‖≤B) (n : ℕ) :
    Measurable (fun p : W × V => repeated m n
      (cutSchwartz μ P hP T p.2 (hT' p.2) (R p.2) (hTb p.2) χ hχ) p.1) := by
  simp_rw [cut_derivative_formula]
  apply Finset.measurable_sum
  intro j hj
  exact (measurable_const.mul ((repeated m j χ).continuous.measurable.comp measurable_fst)).mul
    (observed_deriv_measurable μ P hP T hT m B hB (n-j))

/-- The cutoff Leibniz formula combines finitely many uniform energy
bounds. The estimate works for each parameter in the fixed support,
without any loss of a power of the main scale. -/
theorem cut_deriv_frequency_energy (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (hT : Measurable (fun p : W × X => T p.2 p.1))
    (hT' : ∀ ξ, Measurable (fun x => (T x).adjoint ξ))
    (R : V→ℝ) (hTb : ∀ ξ x, ‖(T x).adjoint ξ‖≤R ξ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (m u : W) (hm : ‖m‖≤1) (B : ℝ) (hB : ∀ x, ‖T x m‖≤B) (n : ℕ)
    (ν : Measure V) (E : ℕ→ℝ≥0∞)
    (hE : ∀ k≤n, (∫⁻ ξ, ENNReal.ofReal (‖observedDeriv μ P T m k u ξ‖^2) ∂ν)≤E k) :
    (∫⁻ ξ, ENNReal.ofReal (‖repeated m n
      (cutSchwartz μ P hP T ξ (hT' ξ) (R ξ) (hTb ξ) χ hχ) u‖^2) ∂ν) ≤
      (n+1 : ℝ≥0∞)*∑ j∈Finset.range (n+1), ENNReal.ofReal ((cutoffFactor χ n j)^2)*E (n-j) := by
  let F (j : ℕ) (ξ : V) := ENNReal.ofReal ((cutoffFactor χ n j)^2) *
    ENNReal.ofReal (‖observedDeriv μ P T m (n-j) u ξ‖^2)
  have hj (j : ℕ) : Measurable (fun ξ => ENNReal.ofReal (‖observedDeriv μ P T m (n-j) u ξ‖^2)) :=
    ENNReal.measurable_ofReal.comp (((observed_deriv_measurable μ P hP T hT m B hB
      (n-j)).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2)
  have hF (j : ℕ) : Measurable (F j) := measurable_const.mul (hj j)
  calc
    _ ≤ ∫⁻ ξ, (n+1 : ℝ≥0∞)*∑ j∈Finset.range (n+1),F j ξ ∂ν := by
      apply lintegral_mono
      intro ξ
      convert ENNReal.ofReal_le_ofReal (cut_pointwise_bound μ P hP T ξ
        (hT' ξ) (R ξ) (hTb ξ) χ hχ m u hm n) using 1
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
        (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [F,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_add
        (Nat.cast_nonneg _) (by norm_num : 0≤(1:ℝ)),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    _ = (n+1 : ℝ≥0∞)*∑ j∈Finset.range (n+1), ∫⁻ ξ,F j ξ ∂ν := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _ => hF j)),
        lintegral_finset_sum _ (fun j _ => hF j)]
    _ ≤ _ := by
      gcongr with j hj'
      dsimp only [F]
      rw [lintegral_const_mul _ (hj j)]
      exact mul_le_mul_right (hE (n-j) (Nat.sub_le _ _)) _

end ConditionalPowers.CutBandEnergy
