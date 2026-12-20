import SliceOscillations.Averages.ProjectedBoxes

/-! The squared norm of the regularized projection, integrated over all
offsets and the half circle, tends to the actual signed Riesz energy. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Regularized

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant AveragedEnergy ProjectedBoxes Projection

def observe (θ : ℝ) (x : Stream) := proj θ (tiny.code x)

def densityAt (w : Stream → ℝ) (d : ℝ) (z : ℝ × ℝ) :=
  density d (observe z.1) w z.2

def angularPair (w : Stream → ℝ) (d : ℝ) (z : ℝ × (Stream × Stream)) :=
  corr d (observe z.1) w z.2

theorem meas_observe : Measurable (fun z : ℝ × Stream => observe z.1 z.2) :=
  by
    have c : Measurable (fun z : ℝ × Stream => tiny.code z.2) :=
      tiny.code_continuous.measurable.comp measurable_snd
    unfold observe Projection.proj
    exact ((Real.continuous_cos.measurable.comp measurable_fst).mul
      (Complex.continuous_re.measurable.comp c)).sub
      ((Real.continuous_sin.measurable.comp measurable_fst).mul
      (Complex.continuous_im.measurable.comp c))

theorem measurable_density {w : Stream → ℝ} (m : BoundedWeight w) (d : ℝ) :
    Measurable (densityAt w d) := by
  have k : Measurable (fun t : (ℝ × ℝ) × Stream =>
      Boxes.box d (observe t.1.1 t.2) t.1.2 * w t.2) :=
    ((Boxes.measurable_box d).comp
      ((meas_observe.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))).mul (m.1.comp measurable_snd)
  exact (k.stronglyMeasurable.integral_prod_right' (ν := p)).measurable

theorem pair_eq (w : Stream → ℝ) (d : ℝ) (z : ℝ × (Stream × Stream)) :
    angularPair w d z = Tent.tent d (proj z.1 (Diffuse.difference z.2)) *
      (w z.2.1 * w z.2.2) := by
  rw [Diffuse.difference,Projection.sub]
  rfl

theorem pair_integrable {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d) :
    Integrable (angularPair w d) (angles.prod (p.prod p)) := by
  refine (integrable_const d⁻¹).mono' ?_
    (ae_of_all _ fun z => ProjectedBoxes.bound hd (observe z.1) m z.2)
  have a : Measurable (angularPair w d) := by
    rw [funext (pair_eq w d)]
    exact ((Tent.cont d).measurable.comp (Projection.cont.measurable.comp
      (measurable_fst.prodMk (Diffuse.measurable_difference.comp measurable_snd)))).mul
      ((m.1.comp (measurable_fst.comp measurable_snd)).mul
        (m.1.comp (measurable_snd.comp measurable_snd)))
  exact a.aestronglyMeasurable

theorem at_angle (θ : ℝ) : Measurable (observe θ) :=
  by
    have c : Measurable (tiny.code) := tiny.code_continuous.measurable
    unfold observe Projection.proj
    exact (measurable_const.mul (Complex.continuous_re.measurable.comp c)).sub
      (measurable_const.mul (Complex.continuous_im.measurable.comp c))

theorem offset_integrable {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d)
    (θ : ℝ) : Integrable (fun y => densityAt w d (θ,y) ^ 2) :=
  (ProjectedBoxes.square hd (at_angle θ) m).1

theorem offset_square {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d)
    (θ : ℝ) : (∫ y, densityAt w d (θ,y) ^ 2) =
      ∫ a, angularPair w d (θ,a) ∂p.prod p := (ProjectedBoxes.square hd (at_angle θ) m).2

theorem density_integrable {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => densityAt w d z ^ 2) (angles.prod volume) := by
  have me : Measurable (fun z => densityAt w d z ^ 2) := (measurable_density m d).pow_const 2
  refine (integrable_prod_iff me.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (offset_integrable m hd),?_⟩
  refine (pair_integrable m hd).integral_prod_left.congr (ae_of_all _ fun θ => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact (offset_square m hd θ).symm

theorem integrated {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => densityAt w d z ^ 2) (angles.prod volume) ∧
    (∫ z, densityAt w d z ^ 2 ∂angles.prod volume) = ∫ a, smooth w d a ∂p.prod p := by
  have i := pair_integrable m hd
  have a := density_integrable m hd
  refine ⟨a,?_⟩
  rw [integral_prod _ a]
  simp_rw [offset_square m hd]
  rw [← integral_prod _ i,integral_prod_symm _ i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp_rw [pair_eq]
  rw [integral_mul_const]
  rfl

theorem limit {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (zero : Tendsto d atTop (𝓝 0))
    {w : Stream → ℝ} (m : BoundedWeight w) :
    Tendsto (fun j => ∫ z, densityAt w (d j) z ^ 2 ∂angles.prod volume)
      atTop (𝓝 (exactEnergy w)) := by
  simp_rw [fun j => (integrated m (hd j)).2]
  exact AveragedEnergy.limit hd zero m

end SliceOscillations.Averages.Regularized
