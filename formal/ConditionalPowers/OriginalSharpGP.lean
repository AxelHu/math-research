import ConditionalPowers.OriginalSharpInteger
import GaussianPins.Small
import GaussianPins.Law
import Mathlib.Tactic
noncomputable section
open Function Set Metric Filter Topology MeasureTheory Real
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpGP
open GaussianPins OriginalSharpInteger OriginalSharpProductSource OriginalSharpModel OriginalSharpPlaneObstruction FibreMeasure
def N (v:Circle):Set ℝ:=project v '' tiny.attractor
def sigma (v:Circle):Measure ℝ:=tiny.natural.map (project v)
instance (v:Circle):IsProbabilityMeasure (sigma v):=Measure.isProbabilityMeasure_map (continuous_project v).measurable.aemeasurable
/-- A concrete 169-map source from GP, including the genuine equal-weight law, carried compact null projection and dense rotations. No projected dimension claim is hidden here. -/
theorem concrete:
    DenseRange (fun k:ℕ=>tiny.unit⁻¹^k) ∧ 1<dimH tiny.attractor ∧
    ∃ v:Circle,IsCompact (N v) ∧ (∀ᵐ z ∂sigma v,z∈N v) ∧ volume (N v)=0:=by
  have hd:=recurrent_rotation tiny_residue tiny.base_as_product
  obtain ⟨v,hv⟩:=(recurrent_dense hd tiny.pos).nonempty
  have z:volume (N v)=0:=tiny.null_projection tiny.base_as_product
    ⟨-117,44,by norm_num [tiny],by norm_num [tiny]⟩ (grid_lattice 6) (by norm_num [tiny]) hv
  have cp:IsCompact (N v):=tiny.compact.image (continuous_project v)
  refine ⟨tiny.rotation_dense tiny_residue,tiny.gt_one tiny_spaced (by norm_num [tiny]),v,cp,?_,z⟩
  change ∀ᵐ y ∂tiny.natural.map (project v),y∈N v
  rw [tiny.projected_law]
  refine (ae_map_iff ((continuous_project v).comp tiny.code_continuous).measurable.aemeasurable cp.measurableSet).mpr ?_
  exact ae_of_all _ (fun x=>mem_image_of_mem _ (mem_range_self x))
/-- The remaining cited Hochman–Shmerkin projection-dimension statement for THIS fixed natural law suffices. No Frostman bound (impossible for this null full-dimensional factor) is imposed. -/
theorem integer (a c d:ℕ) (hs:∀ v:Circle,exactLocal (sigma v) 1):∃ v:Circle,
    let B:=carrier a c d (N v)
    let ρ:=law a c d (sigma v)
    volume (N v)=0 ∧ IsCompact B ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ,x∈B) ∧ exactLocal ρ ((a+c+1:ℕ):ℝ) ∧ dimH B=((a+c+1:ℕ):ℝ≥0∞) ∧
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧ dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
      Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ:=by
  obtain ⟨_,_,v,cp,car,z⟩:=concrete
  exact ⟨v,z,from_scalar a c d _ _ cp car z (hs v)⟩
#print axioms concrete
#print axioms integer
end ConditionalPowers.OriginalSharpGP
