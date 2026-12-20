import SpectralSampling.Detection

/-!
# Atomicity directly from summable squared L² errors

The endpoint uses a countable expansion with distinct eigenvalues.
It does not assume convergence, a conditional identity, a precomputed
profile or ergodicity. The ambient measure need only be finite.
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} (s : Waves μ)

def omitFirst (m : ℕ) : Waves μ where
  preserves := s.preserves
  phase i := s.phase (m+i)
  distinct := fun _ _ he => Nat.add_left_cancel (s.distinct he)
  coeff i := s.coeff (m+i)
  square i := s.square (m+i)
  eigen i := s.eigen (m+i)

theorem remaining_section (m n : ℕ) (x : ℝ) :
    (s.omitFirst m).sectionSum n x = s.sectionSum (m+n) x - s.sectionSum m x := by
  simp only [sectionSum, Finset.sum_range_add, omitFirst, add_sub_cancel_left]

theorem remaining_head (m n : ℕ) (x : ℝ) :
    (s.omitFirst m).head n x = s.head (m+n) x - s.head m x := by
  simp only [head, Finset.sum_range_add, weight, omitFirst, add_sub_cancel_left]

theorem remaining_expands (h : s.expands unitPhase) (m : ℕ) :
    (s.omitFirst m).expands (fun x => unitPhase x - s.sectionSum m x) := by
  have hh := Filter.Tendsto.comp h (tendsto_atTop_mono
    (fun n => Nat.le_add_left n m) tendsto_id)
  refine hh.congr' ?_
  filter_upwards with n
  unfold Function.comp err
  simp only [s.remaining_section, sub_sub_sub_cancel_right]

variable [IsFiniteMeasure μ]

theorem section_bound (h : s.expands unitPhase) (m : ℕ) :
    ∀ᵐ x ∂μ, ‖unitPhase x - s.sectionSum m x‖ ≤ 1+(m:ℝ) := by
  filter_upwards [s.row_total h] with x hx
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm]
  refine add_le_add_right ?_ _
  refine (norm_sum_le _ _).trans ?_
  have hc (i : ℕ) : ‖s.coeff i x‖ ≤ 1 := by
    have hu := hx.summable.le_tsum i (fun j _ => s.weight_nonneg x j)
    rw [hx.tsum_eq] at hu
    unfold weight at hu
    nlinarith [norm_nonneg (s.coeff i x)]
  simpa using (Finset.sum_le_sum (s := Finset.range m) (fun i _ => hc i))

theorem error_profile (h : s.expands unitPhase) :
    (s.profile h).error = s.err unitPhase := by
  funext m
  have hl := s.head_tendsto unit_square (fun x => (phase_norm x).le) h
  simp only [phase_norm, one_pow] at hl
  have ht := (hl.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)).sub_const
    (∫ x, s.head m x ∂μ)
  have hu := (s.omitFirst m).head_tendsto_ae (unit_square.sub (s.sectionSum_sq m))
    (s.section_bound h m) (s.remaining_expands h m)
  have he : (∫ x, (1:ℝ) - s.head m x ∂μ) =
      ∫ x, ‖unitPhase x - s.sectionSum m x‖^2 ∂μ := by
    rw [integral_sub (integrable_const _) (s.head_int m)]
    refine tendsto_nhds_unique (ht.congr' ?_) hu
    filter_upwards with n
    simp only [Function.comp_apply, s.remaining_head, integral_sub (s.head_int _) (s.head_int _)]
  change (∫ x, (1:ℝ) - s.head m x ∂μ) = s.err unitPhase m
  rw [he]
  exact integral_congr_ae (Eventually.of_forall (fun x => congrArg (fun z : ℝ => z^2) (norm_sub_rev (unitPhase x) (s.sectionSum m x))))

/-- A genuine L² expansion criterion on the original Borel space. -/
theorem summable_errors_atomic (hs : Summable (s.err unitPhase)) :
    ∀ᵐ x ∂μ, ∃ a : ℚ, x = (a:ℝ) := by
  have h : s.expands unitPhase := hs.tendsto_atTop_zero
  exact (s.profile h).rational_support (by rwa [s.error_profile h])

/-- Quantitative mass outside odd denominators with short doubling period. -/
theorem summable_errors_mass (hs : Summable (s.err unitPhase)) (J : ℕ) :
    μ (beyond J) ≤ ENNReal.ofReal
      (18 * ∑' i : ℕ, (2:ℝ)^(i+J) * s.err unitPhase (2^(i+J))) := by
  have h : s.expands unitPhase := hs.tendsto_atTop_zero
  have ht := (s.profile h).period_mass
    ((s.profile h).dyadicMass_summable (by rwa [s.error_profile h])) J
  simpa only [Profile.dyadicMass, s.error_profile h] using ht

end
end SpectralSampling.Waves
