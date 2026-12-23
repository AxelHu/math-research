import CutOverlaps.PlaceSelectPulseGap

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (ν : Measure B) [IsProbabilityMeasure ν]

variable [Nonempty B] (flat : ∀ b, ν.real {b} = (Fintype.card B:ℝ)⁻¹)

local notation "cell" => MobiusOverlaps.Cuts.cylinder

include flat in
omit [MeasurableSpace A] [Nonempty B] in
theorem amount (w : Word B m) :
    (Line.independent ν).real (cell 1 w) = ((Fintype.card B:ℝ)⁻¹)^m := by
  have eq : cell 1 w = shift 1 ⁻¹' cell 0 w := by
    ext x
    change block 1 m x = w ↔ block 0 m (shift 1 x) = w
    rw [show block 0 m (shift 1 x) = block 1 m x from funext fun i => by simp [shift,block,add_comm]]
  rw [eq,measureReal_def,←Measure.map_apply (measurable_shift 1)
    (cylinder_measurable 0 w),Line.independent_shift]
  change (Line.independent ν).real (cell 0 w) = _
  rw [Line.Iid.probability]
  simp [Line.Iid.weight,flat]

include flat in
theorem budget {S : Set (Path A)} (hs : MeasurableSet S)
    {R : Type*} [Fintype R] (f : (lay W ⁻¹' S) → R)
    (control : ∀ u v : (lay W ⁻¹' S), f u = f v →
      block 1 m u.val.2 = block 1 m v.val.2) :
    (law W ν).μ.real S ≤ Fintype.card R * ((Fintype.card B:ℝ)⁻¹)^m := by
  let g := fun u : (lay W ⁻¹' S) => block 1 m u.val.2
  have dep : Function.FactorsThrough g f := fun {x y} h => control x y h
  obtain ⟨e,he⟩ := (Function.factorsThrough_iff g).mp dep
  have cover : (lay W ⁻¹' S) ⊆ ⋃ r : R, univ ×ˢ cell 1 (e r) := by
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨f ⟨x,hx⟩,mem_univ _,congrFun he ⟨x,hx⟩⟩
  let ρ := (Cylinder.coin n).prod (Line.independent ν)
  have mass (r : R) : ρ.real (univ ×ˢ cell 1 (e r)) = ((Fintype.card B:ℝ)⁻¹)^m := by
    rw [measureReal_prod_prod,probReal_univ,one_mul,amount ν flat]
  change (ρ.map (lay W)).real S ≤ _
  rw [measureReal_def,Measure.map_apply (meas_lay W) hs]
  refine (measureReal_mono (μ := ρ) cover).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]

end Pulse
end Variation

end CutOverlaps.History.Sets
