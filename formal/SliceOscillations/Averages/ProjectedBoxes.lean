import SliceOscillations.Averages.Boxes
import SliceOscillations.Averages.AveragedEnergy

/-! Horizontal sections of the box pair give the square of the smoothed
density. Vertical sections give the overlap kernel, with absolute integrability. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.ProjectedBoxes

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Boxes AveragedEnergy Majorant

def density (d : ℝ) (f w : Stream → ℝ) (y : ℝ) :=
  ∫ x, box d (f x) y * w x ∂p

def pair (d : ℝ) (f w : Stream → ℝ) (z : (Stream × Stream) × ℝ) :=
  overlap d (f z.1.1) (f z.1.2) z.2 * (w z.1.1 * w z.1.2)

def corr (d : ℝ) (f w : Stream → ℝ) (a : Stream × Stream) :=
  Tent.tent d (f a.1 - f a.2) * (w a.1 * w a.2)

theorem horizontal (d : ℝ) (f w : Stream → ℝ) (y : ℝ) :
    (∫ a, pair d f w (a,y) ∂p.prod p) = density d f w y ^ 2 := by
  rw [density,sq,← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only [pair,overlap]
  ring

theorem vertical (d : ℝ) (f w : Stream → ℝ) (a : Stream × Stream) :
    (∫ y, pair d f w (a,y)) = corr d f w a := by
  unfold pair corr
  dsimp only
  rw [integral_mul_const,area]

theorem absolute {d : ℝ} (hd : 0 < d) (f : Stream → ℝ)
    {w : Stream → ℝ} (m : BoundedWeight w) (a : Stream × Stream) :
    (∫ y, ‖pair d f w (a,y)‖) ≤ d⁻¹ := by
  refine le_trans ?_ ((Boxes.area d (f a.1) (f a.2)).trans_le (Tent.upper hd _))
  have i := Boxes.integrable d (f a.1) (f a.2)
  refine integral_mono (i.mul_const (w a.1 * w a.2)).norm i fun y => ?_
  change ‖overlap d (f a.1) (f a.2) y * (w a.1 * w a.2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Boxes.positive hd _ _ _)]
  exact mul_le_of_le_one_right (Boxes.positive hd _ _ _) (product m _ _)

theorem measurable_pair (d : ℝ) {f w : Stream → ℝ} (mf : Measurable f)
    (m : BoundedWeight w) : Measurable (pair d f w) := by
  have b := m.1
  unfold pair overlap
  exact (((measurable_box d).comp
    ((mf.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
    ((measurable_box d).comp
    ((mf.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).mul
    ((b.comp (measurable_fst.comp measurable_fst)).mul
    (b.comp (measurable_snd.comp measurable_fst)))

theorem norm_integrable {d : ℝ} (hd : 0 < d) {f w : Stream → ℝ} (mf : Measurable f)
    (m : BoundedWeight w) : Integrable
      (fun z : Stream × Stream => ∫ y, ‖pair d f w (z,y)‖) (p.prod p) := by
  have a := measurable_pair d mf m
  refine (integrable_const d⁻¹).mono'
    (a.stronglyMeasurable.norm.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact absolute hd f m z

theorem integrable_pair {d : ℝ} (hd : 0 < d) {f w : Stream → ℝ} (mf : Measurable f)
    (m : BoundedWeight w) : Integrable (pair d f w) ((p.prod p).prod volume) := by
  refine (integrable_prod_iff (measurable_pair d mf m).aestronglyMeasurable).mpr
    ⟨?_,norm_integrable hd mf m⟩
  refine ae_of_all _ fun z => ?_
  change Integrable (fun y => overlap d (f z.1) (f z.2) y * (w z.1 * w z.2))
  exact (Boxes.integrable d (f z.1) (f z.2)).mul_const (w z.1 * w z.2)

theorem square {d : ℝ} (hd : 0 < d) {f w : Stream → ℝ} (mf : Measurable f)
    (m : BoundedWeight w) :
    Integrable (fun y => density d f w y ^ 2) ∧
    (∫ y, density d f w y ^ 2) = ∫ a, corr d f w a ∂p.prod p := by
  have i := integrable_pair hd mf m
  simp_rw [← horizontal]
  refine ⟨i.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ i, integral_prod _ i]
  simp_rw [vertical]

theorem bound {d : ℝ} (hd : 0 < d) (f : Stream → ℝ)
    {w : Stream → ℝ} (m : BoundedWeight w) (a : Stream × Stream) :
    ‖corr d f w a‖ ≤ d⁻¹ := by
  rw [corr,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Tent.nonneg _ _)]
  exact (mul_le_of_le_one_right (Tent.nonneg _ _) (product m _ _)).trans (Tent.upper hd _)

end SliceOscillations.Averages.ProjectedBoxes
