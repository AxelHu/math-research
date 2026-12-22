import CutOverlaps.PairSliceDisk

/-! Disintegration of the actual unnormalised measure by orthogonal
projection. The conditional measure in the conclusion is Mathlib's
regular conditional distribution of the identity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Slice ProbabilityTheory
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {b : A → Space K} {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    {V : Plane K}

def dilate (B : ℝ) (x : Disk K) : Space K := B • x.val

include pos in
theorem dilate_embedding (K : Type*) [Fintype K] :
    MeasurableEmbedding (dilate (K := K) B) := by
  have cts : Continuous (dilate (K := K) B) := continuous_const.smul continuous_subtype_val
  exact cts.measurableEmbedding fun _ _ e => Subtype.ext (smul_right_injective _ pos.ne' e)

include eq in
theorem factor_eq (v : invariant s V) :
    perpendicular V ∘ coding s b = dilate B ∘ point r (normalized norm V) := by
  funext w
  change perpendicular V (coding s b w) = B • Natural.code r (normalized norm V) w
  rw [coding_scale r norm eq,map_smul,projected_code r norm v]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def fibres (s : A → RatioMark K) (b : A → Space K) (p : Process A) :=
  ∀ V, invariant s V → ∀ᵐ z ∂(p.law.map (coding s b)).map (perpendicular V),
    Ball.Hausdorff (condDistrib id (perpendicular V) (p.law.map (coding s b)) z)
      (projected s b p ⊥ - projected s b p V)

include pos eq in
theorem raw_fibre (v : invariant s V) :
    ∀ᵐ z ∂(p.law.map (coding s b)).map (perpendicular V),
      Ball.Hausdorff (condDistrib id (perpendicular V) (p.law.map (coding s b)) z)
        (dim r norm p - dim r (normalized norm V) p) := by
  let u := coding s b
  have mu : Measurable u := measurable_coding_aux r norm eq
  apply on_fibres (μ := p.law)
    (H := fun ξ => Ball.Hausdorff ξ (dim r norm p - dim r (normalized norm V) p))
    (point_measurable r (normalized norm V)) (dilate_embedding pos K)
    mu (perpendicular V).continuous.measurable (factor_eq r norm eq v)
  filter_upwards [conditional_code r norm p v] with z hz
  have e : ∀ x, u x = B • Natural.code r norm x := coding_scale r norm eq
  refine Curve.transport (Natural.measurable r norm) mu (pos.trans_le (le_max_left B B⁻¹))
    ?_ ?_ (difference_nonneg r norm p v) hz.pointwise
  · intro x y
    rw [e,e,dist_smul₀,Real.norm_of_nonneg pos.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  intro x y
  rw [e,e,dist_smul₀,Real.norm_of_nonneg pos.le,←mul_assoc]
  apply le_mul_of_one_le_left dist_nonneg
  exact (inv_mul_cancel₀ pos.ne').ge.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) pos.le)

theorem fibre_formula (contract : ∀ i, (s i).ratio < 1) :
    fibres s b p := by
  obtain ⟨B,c,pos,norm,eq⟩ := rescale b contract
  let r := ClockRange.make s contract
  intro V v
  rw [projected_eq r norm pos eq p inv_bot,dim_bot r norm p,projected_eq r norm pos eq p v]
  exact raw_fibre r norm pos eq p v


end CutOverlaps.Dictionary.MetricCode
