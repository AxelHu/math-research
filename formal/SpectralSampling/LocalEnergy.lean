import SpectralSampling.Waves

/-!
# Localized Parseval and first moment bounds

These statements start with L² approximation, without a projection
hypothesis. A bounded target suffices, even when individual coefficients
are initially given only as square integrable functions.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {μ : Measure ℝ}

def signWave (z : ℂ) := z / (‖z‖:ℂ)

theorem sign_bound (z : ℂ) : ‖signWave z‖ ≤ 1 := by
  rw [signWave, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self_le_one _

theorem sign_pair (z : ℂ) : z * conj (signWave z) = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [signWave, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
    ← Complex.sq_norm, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]

theorem square_distance (f g : ℂ) {C : ℝ} (h : ‖f‖ ≤ C) :
    |‖g‖^2 - ‖f‖^2| ≤ ‖g-f‖^2 + (2*C)*‖g-f‖ := by
  have h1 := norm_sub_norm_le g f
  have h2 := norm_sub_norm_le f g
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg f),
      mul_le_mul_of_nonneg_right h (norm_nonneg (g-f)), sq_nonneg (‖f‖-‖g‖)]
  · nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (g-f)), norm_nonneg g,
      norm_nonneg f, norm_nonneg (g-f)]

namespace Waves

variable (s : Waves μ)

def err (f : ℝ → ℂ) (m : ℕ) := ∫ x, ‖s.sectionSum m x - f x‖^2 ∂μ

def expands (f : ℝ → ℂ) := Tendsto (s.err f) atTop (𝓝 0)

theorem expands_restrict {B : Set ℝ} (hB : Stable μ B) {f : ℝ → ℂ}
    (hf : Square μ f) (he : s.expands f) : (s.restrict hB).expands f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
  · intro m
    exact integral_nonneg (fun x => sq_nonneg _)
  · intro m
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun x => sq_nonneg _)) (((s.sectionSum_sq m).sub hf).sq)

variable [IsFiniteMeasure μ]

theorem average_coefficient {i m : ℕ} (hi : i < m) :
    (∫ x, ‖s.coeff i x‖ ∂μ) ≤ ∫ x, ‖s.sectionSum m x‖ ∂μ := by
  let g (x : ℝ) := signWave (s.coeff i x)
  have hg : Square μ g := by
    have hm := (s.square i).meas
    exact Square.of_bound (hm.div (Complex.continuous_ofReal.measurable.comp hm.norm))
      (fun x => sign_bound _)
  have eg : eigenAt μ (s.phase i) g := by
    filter_upwards [s.eigen i] with x hx
    unfold g signWave
    rw [hx, norm_mul, phase_norm, one_mul, mul_div_assoc]
  have ht := s.select hi hg eg
  have hp (x : ℝ) : s.coeff i x * conj (g x) = (‖s.coeff i x‖:ℂ) := sign_pair _
  simp only [hp, integral_complex_ofReal] at ht
  have hz := norm_integral_le_integral_norm
    (μ := μ) (fun x => s.sectionSum m x * conj (g x))
  rw [ht, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))] at hz
  refine hz.trans (integral_mono ((s.sectionSum_sq m).pair hg).norm
    (s.sectionSum_sq m).integrable.norm ?_)
  intro x
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (sign_bound _)

theorem small_residual {f : ℝ → ℂ} (hf : Square μ f) (he : s.expands f) :
    Tendsto (fun m => ∫ x, ‖s.sectionSum m x - f x‖ ∂μ) atTop (𝓝 0) :=
  l1_tends_zero (fun m => (s.sectionSum_sq m).sub hf) he

theorem local_coefficient {B : Set ℝ} (hB : Stable μ B) {f : ℝ → ℂ}
    (hf : Square μ f) (he : s.expands f) (i : ℕ) :
    (∫ x in B, ‖s.coeff i x‖ ∂μ) ≤ ∫ x in B, ‖f x‖ ∂μ := by
  have h := (s.restrict hB).small_residual (hf.restrict B) (s.expands_restrict hB hf he)
  have ht := h.add_const (∫ x in B, ‖f x‖ ∂μ)
  rw [zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop i] with m hi
  refine ((s.restrict hB).average_coefficient hi).trans ?_
  have ha := ((s.restrict hB).sectionSum_sq m).integrable
  have hb := (hf.restrict B).integrable
  refine le_trans ?_ (integral_add (ha.sub hb).norm hb.norm).le
  exact integral_mono ha.norm ((ha.sub hb).norm.add hb.norm) (fun x =>
    sub_le_iff_le_add.mp (norm_sub_norm_le ((s.restrict hB).sectionSum m x) (f x)))

theorem head_tendsto_ae {f : ℝ → ℂ} (hf : Square μ f) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (he : s.expands f) :
    Tendsto (fun m => ∫ x, s.head m x ∂μ) atTop (𝓝 (∫ x, ‖f x‖^2 ∂μ)) := by
  have hl := (s.small_residual hf he).const_mul (2*C)
  have ht := Filter.Tendsto.add he hl
  rw [mul_zero, zero_add] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) ?_
  intro m
  have hi := ((s.sectionSum_sq m).sub hf)
  change ‖(∫ x, s.head m x ∂μ) - (∫ x, ‖f x‖^2 ∂μ)‖ ≤
    (∫ x, ‖s.sectionSum m x - f x‖^2 ∂μ) + (2*C) * (∫ x, ‖s.sectionSum m x - f x‖ ∂μ)
  rw [← s.energy m, ← integral_sub (s.sectionSum_sq m).sq hf.sq, ← integral_const_mul,
    ← integral_add hi.sq (hi.integrable.norm.const_mul _)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((s.sectionSum_sq m).sq.sub hf.sq).norm (hi.sq.add (hi.integrable.norm.const_mul _)) ?_)
  filter_upwards [hb] with x hx
  exact square_distance (f x) (s.sectionSum m x) hx

theorem head_tendsto {f : ℝ → ℂ} (hf : Square μ f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (he : s.expands f) :
    Tendsto (fun m => ∫ x, s.head m x ∂μ) atTop (𝓝 (∫ x, ‖f x‖^2 ∂μ)) :=
  s.head_tendsto_ae hf (Eventually.of_forall hb) he

theorem local_energy {B : Set ℝ} (hB : Stable μ B) {f : ℝ → ℂ} (hf : Square μ f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (he : s.expands f) :
    Tendsto (fun m => ∫ x in B, s.head m x ∂μ) atTop (𝓝 (∫ x in B, ‖f x‖^2 ∂μ)) :=
  (s.restrict hB).head_tendsto (hf.restrict B) hb (s.expands_restrict hB hf he)

end Waves
end
end SpectralSampling
