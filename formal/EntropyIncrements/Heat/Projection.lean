import EntropyIncrements.Heat.Posterior
import EntropyIncrements.GaussRotate

/-!
# Projection on the Gaussian observation

Each summand is first written in the coordinate of the observed value.
After this translation the two projection identities are finite sums.
No separation of the signal values is required.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace EntropyIncrements.Gauss

private theorem integrable_density_mul {f : ℝ → ℝ} (hf : Integrable f std) :
    Integrable (fun g => gaussianPDFReal 0 1 g * f g) := by
  unfold std at hf
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (ae_of_all volume (fun _ => gaussianPDF_lt_top))).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

private theorem integral_density_mul (f : ℝ → ℝ) :
    (∫ g, f g ∂std) = ∫ g, gaussianPDFReal 0 1 g * f g := by
  unfold std
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]

variable {Ω : Type*} [Fintype Ω]

/-- Change variables separately on each label. This also works for signed weights. -/
theorem integral_observation (w u : Ω → ℝ) (f : Ω → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) std) :
    (∑ i, w i * ∫ g, f i g ∂std) =
      ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ *
        ∑ i, w i * bell (x - u i) * f i (x - u i) := by
  let F : Ω → ℝ → ℝ := fun i x => w i *
    (gaussianPDFReal 0 1 (x - u i) * f i (x - u i))
  have hF : ∀ i, Integrable (F i) := fun i =>
    ((integrable_density_mul (hf i)).comp_sub_right (u i)).const_mul (w i)
  calc
    _ = ∑ i, ∫ x, F i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold F
      rw [integral_const_mul, integral_density_mul]
      exact congrArg (w i * ·) (integral_sub_right_eq_self
        (fun g => gaussianPDFReal 0 1 g * f i g) (u i)).symm
    _ = ∫ x, ∑ i, F i x := (integral_finset_sum univ (fun i _ => hF i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, gaussianPDFReal, bell, NNReal.coe_one, mul_one, sub_zero]
      ring

theorem std_square_add_integrable (c : ℝ) : Integrable (fun g : ℝ => g^2 + c) std :=
  std_mem.integrable_sq.add (integrable_const _)

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem sample_memLp (t : ℝ) (i : Ω) : MemLp (sample w Y t i) 2 std := by
  rw [memLp_two_iff_integrable_sq (sample_continuous w Y hw hw1 t i).aestronglyMeasurable]
  refine (std_square_add_integrable (2 / w i)).mono'
    ((sample_continuous w Y hw hw1 t i).pow 2).aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sample_sq_le w Y hw hw1 t i g

theorem posteriorSq_integrable (t : ℝ) (i : Ω) :
    Integrable (fun g => posteriorSq w Y t (g + exp t * Y i)) std := by
  have h := (posteriorSq_continuous w Y hw hw1 t).comp
    (show Continuous (fun g : ℝ => g + exp t * Y i) by fun_prop)
  refine (std_square_add_integrable (2 / w i)).mono' h.aestronglyMeasurable ?_
  filter_upwards with g
  have hn := (sq_nonneg _).trans (score_sq_le_posteriorSq w Y hw hw1 t (g + exp t * Y i))
  rw [Real.norm_of_nonneg hn]
  exact posteriorSq_le w Y hw hw1 t i g

theorem info_integrable (i : Ω) (t : ℝ) : Integrable (info w Y i t) std := by
  refine (std_square_add_integrable |log (w i)|).mono'
    (info_continuous w Y hw hw1 i t).aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs]
  exact info_abs_le w Y hw hw1 i t g

/-- Tests only need to be square integrable under each shifted noise law. -/
theorem score_projection_of_memLp (t : ℝ) (φ : ℝ → ℝ)
    (hm : ∀ i, MemLp (fun g => φ (g + exp t * Y i)) 2 std) :
    (∑ i, w i * ∫ g, φ (g + exp t * Y i) * sample w Y t i g ∂std) =
      -∑ i, w i * ∫ g, φ (g + exp t * Y i) * g ∂std := by
  let u : Ω → ℝ := fun i => exp t * Y i
  have ha := integral_observation w u
    (fun i g => φ (g + exp t * Y i) * sample w Y t i g)
    (fun i => (hm i).integrable_mul (sample_memLp w Y hw hw1 t i))
  have hb := integral_observation w u
    (fun i g => φ (g + exp t * Y i) * g)
    (fun i => (hm i).integrable_mul std_mem)
  rw [ha, hb, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [u, sample, sub_add_cancel]
  rw [← mul_neg]
  congr 1
  calc
    _ = φ x * (score w Y t x * mix w Y t x) := by
      unfold mix
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [score_mul_mix w Y hw hw1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The continuous-test version used when comparing two observed scores. -/
theorem score_projection (t : ℝ) (φ : ℝ → ℝ) (_hc : Continuous φ)
    (hm : ∀ i, MemLp (fun g => φ (g + exp t * Y i)) 2 std) :
    (∑ i, w i * ∫ g, φ (g + exp t * Y i) * sample w Y t i g ∂std) =
      -∑ i, w i * ∫ g, φ (g + exp t * Y i) * g ∂std :=
  score_projection_of_memLp w Y hw hw1 t φ hm

theorem posteriorSq_mean (t : ℝ) :
    (∑ i, w i * ∫ g, posteriorSq w Y t (g + exp t * Y i) ∂std) = 1 := by
  let u : Ω → ℝ := fun i => exp t * Y i
  have ha := integral_observation w u (fun i g => posteriorSq w Y t (g + exp t * Y i))
    (posteriorSq_integrable w Y hw hw1 t)
  have hb := integral_observation w u (fun _ g => g^2) (fun _ => std_mem.integrable_sq)
  rw [ha]
  simp only [std_sq, mul_one, hw1] at hb
  rw [hb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [u, sub_add_cancel]
  congr 1
  rw [← Finset.sum_mul, ← mul_comm (posteriorSq w Y t x)]
  change posteriorSq w Y t x * mix w Y t x = _
  rw [posteriorSq_mul_mix w Y hw hw1]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sample_mean (t : ℝ) :
    (∑ i, w i * ∫ g, sample w Y t i g ∂std) = 0 := by
  have h := score_projection_of_memLp w Y hw hw1 t (fun _ => 1) (fun _ => memLp_const _)
  simpa only [one_mul, std_id, mul_zero, Finset.sum_const_zero, neg_zero] using h

theorem sample_mul_noise (t : ℝ) :
    (∑ i, w i * ∫ g, sample w Y t i g * g ∂std) = -fisher w Y t := by
  have h := score_projection_of_memLp w Y hw hw1 t (score w Y t)
    (sample_memLp w Y hw hw1 t)
  simpa only [sample, fisher, sq, neg_neg] using congrArg Neg.neg h.symm

theorem noise_mul_sample (t : ℝ) :
    (∑ i, w i * ∫ g, g * sample w Y t i g ∂std) = -fisher w Y t := by
  rw [← sample_mul_noise w Y hw hw1]
  refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  exact integral_congr_ae (ae_of_all _ (fun g => mul_comm _ _))

theorem fisher_le_one (t : ℝ) : fisher w Y t ≤ 1 := by
  rw [← posteriorSq_mean w Y hw hw1 t]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
  exact integral_mono (sample_memLp w Y hw hw1 t i).integrable_sq
    (posteriorSq_integrable w Y hw hw1 t i) fun g => score_sq_le_posteriorSq w Y hw hw1 t _

/-- The rightmost component has a strictly negative score at noise value one.
Continuity and the strictly positive Gaussian density give positive Fisher information. -/
theorem fisher_pos (t : ℝ) : 0 < fisher w Y t := by
  letI := alphabet_nonempty w hw1
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => exp t * Y j) Finset.univ_nonempty
  have hs : sample w Y t i 1 < 0 := by
    unfold sample score
    refine div_neg_of_neg_of_pos (Finset.sum_neg (fun j hj => ?_) Finset.univ_nonempty)
      (mix_pos w Y hw hw1 t _)
    exact mul_neg_of_pos_of_neg (mul_pos (hw j) (bell_pos _))
      (by linarith only [hmax j hj])
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le
    (integral_nonneg (fun _ => sq_nonneg _))) ⟨i, hi, mul_pos (hw i) ?_⟩
  rw [integral_density_mul]
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1)
    (Continuous.mul ?_ ((sample_continuous w Y hw hw1 t i).pow 2))
    (integrable_density_mul (sample_memLp w Y hw hw1 t i).integrable_sq)
    (fun g => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
    (mul_ne_zero (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (pow_ne_zero _ hs.ne))
  unfold gaussianPDFReal
  fun_prop

theorem mean_infoRate (t : ℝ) :
    (∑ i, w i * ∫ g, infoRate w Y i t g ∂std) = 1 - fisher w Y t := by
  calc
    _ = (∑ i, w i * ∫ g, posteriorSq w Y t (g + exp t * Y i) ∂std) +
        (∑ i, w i * ∫ g, g * sample w Y t i g ∂std) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : Integrable (fun g => g * sample w Y t i g) std :=
        std_mem.integrable_mul (sample_memLp w Y hw hw1 t i)
      unfold infoRate
      rw [integral_add (posteriorSq_integrable w Y hw hw1 t i) h, mul_add]
    _ = _ := by
      rw [posteriorSq_mean w Y hw hw1, noise_mul_sample w Y hw hw1, sub_eq_add_neg]

end EntropyIncrements.Gauss
