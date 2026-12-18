import ConditionalPowers.LocalizedTail

/-! A genuine deleted positive submeasure costs only its mass times
the L¹ size of the smoothing kernel, which is scale invariant. -/
noncomputable section
namespace ConditionalPowers.BandDeletion
open MeasureTheory Metric Set LocalizedTail
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def bandNorm (g : V→ℂ) (μ : Measure V) : ℝ≥0∞ :=
  ∫⁻ x, ‖smoothed g μ x‖ₑ

theorem smoothed_l1 (g : V→ℂ) (hg : Measurable g) (μ : Measure V) [SFinite μ] :
    bandNorm g μ ≤ (∫⁻ z, ‖g z‖ₑ)*μ univ := by
  apply (lintegral_mono (fun x => enorm_integral_le_lintegral_enorm (fun y => g (x-y)))).trans
  have hC : Measurable (fun z : V×V => ‖g (z.1-z.2)‖ₑ) :=
    hg.enorm.comp (measurable_fst.sub measurable_snd)
  change (∫⁻ x, ∫⁻ y, ‖g (x-y)‖ₑ ∂μ) ≤ _
  rw [lintegral_lintegral_swap hC.aemeasurable, ← lintegral_const]
  apply lintegral_mono
  intro y
  have hp := measurePreserving_sub_right (volume : Measure V) y
  change (∫⁻ x, ‖g (x-y)‖ₑ) ≤ _
  rw [← lintegral_map hg.enorm hp.measurable,hp.map_eq]

theorem dilated_l1_eq (g : V→ℂ) (hg : Measurable g) {a : ℝ} (ha : 0<a) :
    (∫⁻ z,‖dilated g a z‖ₑ) = ∫⁻ z, ‖g z‖ₑ := by
  have h := dilated_exterior g hg ha (-1)
  have h0 : closedBall (0:V) (-1) = ∅ := closedBall_eq_empty.mpr (by norm_num)
  have h1 : closedBall (0:V) (a * (-1)) = ∅ := closedBall_eq_empty.mpr (by linarith)
  simpa only [h0,h1,compl_empty,Measure.restrict_univ] using h

theorem smoothed_bounded_measurable (g : V→ℂ) (hg : Measurable g)
    (μ : Measure V) [IsFiniteMeasure μ] :
    Measurable (smoothed g μ) := by
  have hC : Measurable (fun z : V×V => g (z.1-z.2)) :=
    hg.comp (measurable_fst.sub measurable_snd)
  exact (hC.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem bandNorm_add (g : V→ℂ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ x, ‖g x‖≤B) (μ ν : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    bandNorm g (μ+ν) ≤ bandNorm g μ+bandNorm g ν := by
  unfold bandNorm
  rw [← lintegral_add_left (smoothed_bounded_measurable g hg μ).enorm]
  apply lintegral_mono
  intro x
  let f (y : V) := g (x-y)
  have hf : Measurable f := hg.comp (measurable_const.sub measurable_id)
  have hm : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun _ => hB _)
  have hn : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun _ => hB _)
  dsimp only [smoothed]
  rw [integral_add_measure hm hn]
  exact enorm_add_le _ _

theorem positive_deletion_cost (g : V→ℂ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ x, ‖g x‖≤B) (μ ν : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ} (ha : 0<a) :
    bandNorm (dilated g a) (μ+ν) ≤
      bandNorm (dilated g a) μ + (∫⁻ z, ‖g z‖ₑ)*ν univ := by
  have H : Measurable (dilated g a) := measurable_const.mul (hg.comp (measurable_const.smul measurable_id))
  have hB' (x : V) : ‖dilated g a x‖≤|a^Module.finrank ℝ V| * B := by
    rw [dilated,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  refine (bandNorm_add _ H _ hB' μ ν).trans (add_le_add le_rfl ?_)
  exact (smoothed_l1 _ H ν).trans_eq (by rw [dilated_l1_eq g hg ha])

end ConditionalPowers.BandDeletion
