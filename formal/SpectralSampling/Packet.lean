import SpectralSampling.Cross

/-!
# A quadratic obstruction for each individual finite packet

There is no requirement that the packet be optimal, or that different
packet sizes use consistent phases or coefficients.
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ} (s : Waves μ)

def loss (m : ℕ) := project μ (fun x => ‖s.sectionSum m x - unitPhase x‖^2)

theorem loss_nonneg (m : ℕ) : 0 ≤ᵐ[μ] s.loss m := project_nonneg (fun _ => sq_nonneg _)

theorem loss_meas (m : ℕ) : Measurable[events μ] (s.loss m) := project_meas _ _

theorem loss_int (m : ℕ) : Integrable (s.loss m) μ := project_int _ _

variable [IsFiniteMeasure μ]

theorem loss_mean (m : ℕ) : (∫ x, s.loss m x ∂μ) = s.err unitPhase m :=
  project_mean μ _

theorem loss_event {B : Set ℝ} (hB : Stable μ B) (m : ℕ) :
    (∫ x in B, s.loss m x ∂μ) = (s.restrict hB).err unitPhase m :=
  project_event hB ((s.sectionSum_sq m).sub unit_square).sq

omit [IsFiniteMeasure μ] in
theorem energy_event {B : Set ℝ} (hB : Stable μ B) (m : ℕ) :
    (∫ x in B, ‖s.sectionSum m x‖^2 ∂μ) = ∫ x in B, s.head m x ∂μ :=
  (s.restrict hB).energy m

theorem local_cross {B : Set ℝ} (hB : Stable μ B) (r m : ℕ) :
    (∫ x in B, distanceEnergy μ r x ∂μ) ≤ (s.restrict hB).err (displacement r) m +
      (m:ℝ)*(∫ x in B, (distanceEnergy μ r x)^2 ∂μ) := by
  have hg := displacement_square s.preserves.measurable r (μ := μ)
  have hu := s.sectionSum_sq m
  have hi := integral_mono (hg.sq.restrict.add hu.sq.restrict)
    ((hu.sub hg).sq.restrict.add (s.crossSum_int r m).restrict)
    (s.point_cross r m) (μ := μ.restrict B)
  simp only [Pi.add_apply] at hi
  rw [integral_add hg.sq.restrict hu.sq.restrict, s.energy_event hB m,
    integral_add (hu.sub hg).sq.restrict (s.crossSum_int r m).restrict] at hi
  conv_lhs => rw [distanceEnergy, project_event hB hg.sq]
  change _ ≤ (∫ x in B, ‖s.sectionSum m x - displacement r x‖^2 ∂μ) + _
  linarith [s.crossSum_bound hB r m]

/-- The conditional quadratic estimate uses one finite prefix only. -/
theorem packet_obstruction (r m : ℕ) :
    ∀ᵐ x ∂μ, distanceEnergy μ r x ≤ 4 * s.loss m x + (m:ℝ)*(distanceEnergy μ r x)^2 := by
  have hd : Measurable[events μ] (distanceEnergy μ r) := project_meas _ _
  have ih := (s.loss_int m).const_mul 4
  have id := (energy_square_int s.preserves r).const_mul (m:ℝ)
  refine event_comparison hd (((s.loss_meas m).const_mul 4).add
    ((hd.pow_const 2).const_mul (m:ℝ))) (project_int _ _) (ih.add id) ?_
  intro B hB
  rw [integral_add ih.restrict id.restrict, integral_const_mul, integral_const_mul, s.loss_event hB m]
  refine ((s.shifted r).local_cross hB r m).trans ?_
  exact add_le_add_left ((s.restrict hB).shift_bound r m) _

omit [IsFiniteMeasure μ] in
/-- Weighted two-term bound with the cheaper coefficient on g. -/
theorem split_square (f g : ℂ) :
    ‖f‖^2 ≤ 3*‖f-g‖^2 + 3/2*‖g‖^2 := by
  have h : ‖f‖ ≤ ‖f-g‖ + ‖g‖ := sub_le_iff_le_add.mp (norm_sub_norm_le f g)
  nlinarith [norm_nonneg f, sq_nonneg (2*‖f-g‖-‖g‖)]

omit [IsFiniteMeasure μ] in
theorem energy_split {f g : ℝ → ℂ} (hf : Square μ f) (hg : Square μ g) :
    (∫ x, ‖f x‖^2 ∂μ) ≤ 3*(∫ x, ‖f x-g x‖^2 ∂μ) + 3/2*(∫ x, ‖g x‖^2 ∂μ) := by
  have h := integral_mono hf.sq (((hf.sub hg).sq.const_mul 3).add (hg.sq.const_mul (3/2)))
    (fun x => split_square (f x) (g x))
  simp only [Pi.add_apply] at h
  rw [integral_add ((hf.sub hg).sq.const_mul _) (hg.sq.const_mul _),
    integral_const_mul, integral_const_mul] at h
  exact h

end
end SpectralSampling.Waves
