import SpectralSampling.Events

/-!
# First moments against invariant weights

The estimate is valid on every invariant event and does not require
the coefficient to be the projection of the target.
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (s : Waves μ)

def cross (r i : ℕ) (x : ℝ) := 2 * (‖displacement r x‖ * ‖s.coeff i x‖)

def crossSum (r m : ℕ) (x : ℝ) := ∑ i ∈ Finset.range m, s.cross r i x

theorem cross_int (r i : ℕ) : Integrable (s.cross r i) μ := by
  have hi := ((displacement_square s.preserves.measurable r).pair (s.square i)).norm
  simp only [norm_mul, Complex.norm_conj] at hi
  exact hi.const_mul 2

theorem crossSum_int (r m : ℕ) : Integrable (s.crossSum r m) μ :=
  integrable_finset_sum _ (fun i _ => s.cross_int r i)

theorem cross_bound {B : Set ℝ} (hB : Stable μ B) (r i : ℕ) :
    (∫ x in B, s.cross r i x ∂μ) ≤
      (∫ x in B, s.weight x i ∂μ) + ∫ x in B, (distanceEnergy μ r x)^2 ∂μ := by
  let a (x : ℝ) := ‖displacement r x‖
  let b (x : ℝ) := ‖s.coeff i x‖
  have ib : Integrable (fun x => b x ^ 2) μ := (s.square i).sq
  have ia : Integrable a μ := (displacement_square s.preserves.measurable r).integrable.norm
  have ibm : Measurable[events μ] b := by
    apply event_meas (s.square i).meas.norm
    filter_upwards [s.eigen i] with x hx
    rw [hx, norm_mul, phase_norm, one_mul]
  have iab : Integrable (a * b) μ := by
    have hi := ((displacement_square s.preserves.measurable r).pair (s.square i)).norm
    simp only [norm_mul, Complex.norm_conj] at hi
    exact hi
  have he : project μ (a*b) =ᵐ[μ] project μ a * b :=
    condExp_mul_of_stronglyMeasurable_right ibm.stronglyMeasurable iab ia
  have hmean : (∫ x in B, s.cross r i x ∂μ) =
      ∫ x in B, 2 * (project μ (a*b) x) ∂μ := by
    change (∫ x in B, 2 * ((a*b) x) ∂μ) = _
    rw [integral_const_mul, integral_const_mul, project_event hB iab]
  refine hmean.le.trans ?_
  refine le_trans ?_ (integral_add ib.restrict (energy_square_int s.preserves r).restrict).le
  refine integral_mono_ae ((project_int μ (a*b)).const_mul 2).restrict
    (ib.restrict.add (energy_square_int s.preserves r).restrict) ?_
  filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae (first_le_energy s.preserves r)]
    with x hx hy
  change 2 * (project μ (a*b) x) ≤ b x ^ 2 + (distanceEnergy μ r x)^2
  change project μ a x ≤ distanceEnergy μ r x at hy
  rw [hx, Pi.mul_apply]
  have hnn : 0 ≤ b x := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hy hnn, sq_nonneg (distanceEnergy μ r x - b x)]

theorem crossSum_bound {B : Set ℝ} (hB : Stable μ B) (r m : ℕ) :
    (∫ x in B, s.crossSum r m x ∂μ) ≤
      (∫ x in B, s.head m x ∂μ) + (m:ℝ)*(∫ x in B, (distanceEnergy μ r x)^2 ∂μ) := by
  unfold crossSum head
  rw [integral_finset_sum _ (fun i _ => (s.cross_int r i).restrict),
    integral_finset_sum _ (f := fun i x => s.weight x i) (fun i _ => ((s.square i).sq).restrict)]
  have he := Finset.sum_le_sum (s := Finset.range m) (fun i _ => s.cross_bound hB r i)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using he

omit [IsFiniteMeasure μ] in
theorem point_cross (r m : ℕ) (x : ℝ) :
    ‖displacement r x‖^2 + ‖s.sectionSum m x‖^2 ≤
      ‖s.sectionSum m x - displacement r x‖^2 + s.crossSum r m x := by
  have hv : s.crossSum r m x = 2 * ‖displacement r x‖ *
      (∑ i ∈ Finset.range m, ‖s.coeff i x‖) := by
    unfold crossSum cross
    simp only [Finset.mul_sum, mul_assoc]
  rw [hv]
  have hs : ‖s.sectionSum m x‖ ≤ ∑ i ∈ Finset.range m, ‖s.coeff i x‖ := norm_sum_le _ _
  have hn := abs_norm_sub_norm_le (s.sectionSum m x) (displacement r x)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hsq
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg (displacement r x))]

end
end SpectralSampling.Waves
