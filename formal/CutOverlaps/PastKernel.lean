import CutOverlaps.PastGrid

/-! The normalized restriction of the path law maps to the same
finite posterior used by the deterministic cut. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet

variable {Ω F I : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [Fintype F]
    [MeasurableSingletonClass F] {P : Measure F} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → F}
    (mp : MeasurePreserving f μ P) (C : Set F)

include mp in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem pull_mass : μ.real (f ⁻¹' C) = P.real C := by
  rw [measureReal_def,measureReal_def,←mp.map_eq,Measure.map_apply mp.measurable
    (Set.toFinite C).measurableSet]

include mp in
omit [IsProbabilityMeasure P] in
theorem pull_positive (live : 0 < P.real C) : μ (f ⁻¹' C) ≠ 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).not.mp
    ((pull_mass mp C).symm ▸ live.ne')

include mp in
theorem kernel_map (live : 0 < P.real C) :
    (ProbabilityTheory.cond μ (f ⁻¹' C)).map f =
      (Kernel.sample P C).mass.map (Kernel.sample P C).value := by
  let d := Kernel.sample P C
  let Q := ProbabilityTheory.cond μ (f ⁻¹' C)
  letI : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure (pull_positive mp C live)
  have h (g : F → ℝ) : (∫ x, g (f x) ∂Q) = ∫ i, g (d.value i) ∂d.mass := by
    unfold Q ProbabilityTheory.cond
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,Kernel.transfer_on mp,
      d.integrate]
    change (μ.real (f ⁻¹' C))⁻¹ * _ = d.mean g
    unfold d
    rw [pull_mass mp C,Kernel.mean P _ live,div_eq_inv_mul]
  change Q.map f = d.mass.map d.value
  have mv := measurable_of_finite d.value
  haveI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map mp.measurable.aemeasurable
  haveI : IsProbabilityMeasure (d.mass.map d.value) := Measure.isProbabilityMeasure_map mv.aemeasurable
  ext S hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (Q.map f).real S = (d.mass.map d.value).real S
  rw [←integral_indicator_one hs,←integral_indicator_one hs,
    integral_map mp.measurable.aemeasurable ((integrable_const _).indicator hs).aestronglyMeasurable,
    integral_map mv.aemeasurable ((integrable_const _).indicator hs).aestronglyMeasurable]
  exact h _

include mp in
theorem kernel_price (live : 0 < P.real C) (g : F → I) :
    entropy (ProbabilityTheory.cond μ (f ⁻¹' C)) Set.univ
      ((label g).read mp.measurable) (blank _) =
      price (Kernel.sample P C).mass (fun i => g ((Kernel.sample P C).value i)) := by
  let d := Kernel.sample P C
  let Q := ProbabilityTheory.cond μ (f ⁻¹' C)
  letI : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure (pull_positive mp C live)
  have a := read_entropy mp.measurable Q (label g) (blank _)
  have b := read_entropy (measurable_of_finite d.value) d.mass (label g) (blank _)
  rw [show Q.map f = d.mass.map d.value from kernel_map mp C live] at a
  exact a.trans b.symm

end CutOverlaps.Dictionary.Past
