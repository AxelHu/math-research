import CutOverlaps.PairMetricScale
import CutOverlaps.PairCurveBalls

/-! Unnormalised coding. Every initial point yields the same limit.
A common dilation transports both the whole law and every projection. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {b : A → Space K} {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)

def coding (s : A → RatioMark K) (b : A → Space K) (w : Path A) :=
  limUnder atTop (fun n => multiply (Affine.letter (RatioMark.linear s) b) n w 0)

include eq in
theorem dilated (w : Path A) :
    Tendsto (fun n => multiply (Affine.letter (RatioMark.linear s) b) n w 0) atTop
      (𝓝 (B • Natural.code r norm w)) := by
  apply ((tendsto_const_nhds (x := B)).smul (Natural.tends r norm w)).congr
  intro n
  rw [Natural.B,Affine.point,scale_word eq,smul_zero]

include eq in
theorem coding_scale (w : Path A) : coding s b w = B • Natural.code r norm w :=
  (dilated r norm eq w).limUnder_eq

include r in
theorem vanishes (w : Path A) (x : Space K) :
    Tendsto (fun n => multiply (RatioMark.linear s) n w x) atTop (𝓝 0) := by
  have bound := (Ball.periods_zero.comp (Natural.grows r w)).mul_const ‖x‖
  rw [zero_mul] at bound
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
    (fun _ => dist_nonneg) ?_
  intro n
  dsimp only [Function.comp_apply]
  rw [←RatioMark.act_word,dist_zero_right,Layout.scaled_difference]
  exact mul_le_mul_of_nonneg_right (Natural.ratio _ _) (norm_nonneg _)

include r norm eq in
theorem independent (w : Path A) (x : Space K) :
    Tendsto (fun n => multiply (Affine.letter (RatioMark.linear s) b) n w x) atTop
      (𝓝 (coding s b w)) := by
  have h := (dilated r norm eq w).add (vanishes r w x)
  rw [add_zero,←coding_scale r norm eq] at h
  apply h.congr
  intro n
  exact (Affine.action _ _ n w x).symm

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include r norm eq in
theorem measurable_coding_aux : Measurable (coding s b) := by
  rw [show coding s b = fun w => B • Natural.code r norm w from funext (coding_scale r norm eq)]
  exact measurable_const.smul (Natural.measurable r norm)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem scale_dim {u v : Path A → Space K} (mu : Measurable u) (mv : Measurable v)
    (pos : 0 < B) (e : ∀ w, v w = B • u w)
    {D : ℝ} (nonneg : 0 ≤ D) (h : Ball.Hausdorff (p.law.map u) D) :
    Ball.Hausdorff (p.law.map v) D := by
  refine Curve.transport mu mv (pos.trans_le (le_max_left B B⁻¹)) ?_ ?_ nonneg h.pointwise
  · intro x y
    rw [e,e,dist_smul₀,Real.norm_of_nonneg pos.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  intro x y
  rw [e,e,dist_smul₀,Real.norm_of_nonneg pos.le,←mul_assoc]
  apply le_mul_of_one_le_left dist_nonneg
  exact (inv_mul_cancel₀ pos.ne').ge.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) pos.le)


def law (s : A → RatioMark K) (b : A → Space K) (p : Process A) :=
  p.law.map (coding s b)

def projected (s : A → RatioMark K) (b : A → Space K) (p : Process A) (T : Plane K) :=
  (Ball.lowerDimension ((law s b p).map (perpendicular T))).toReal

include pos eq in
theorem dimension_scale : Ball.Hausdorff (law s b p) (dim r norm p) :=
  scale_dim p (Natural.measurable r norm) (measurable_coding_aux r norm eq)
    pos (coding_scale r norm eq) (nn r norm p) (dim_spec r norm p)

include pos eq in
theorem projected_scale {T : Plane K} (t : invariant s T) :
    Ball.Hausdorff ((law s b p).map (perpendicular T)) (dim r (normalized norm T) p) := by
  have mc := measurable_coding_aux r norm eq
  have mp := (perpendicular T).continuous.measurable
  rw [law,Measure.map_map mp mc]
  refine scale_dim p (Natural.measurable r (normalized norm T)) (mp.comp mc) pos ?_
    (nn r _ p) (dim_spec r _ p)
  intro w
  rw [Function.comp_apply,coding_scale r norm eq,map_smul,projected_code r norm t]

include pos eq in
theorem projected_eq {T : Plane K} (t : invariant s T) :
    projected s b p T = dim r (normalized norm T) p := by
  rw [projected,(projected_scale r norm pos eq p t).lower,ENNReal.toReal_ofReal (nn r _ p)]


end CutOverlaps.Dictionary.MetricCode
