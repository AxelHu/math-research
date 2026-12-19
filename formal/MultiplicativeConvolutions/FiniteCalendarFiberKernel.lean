import MultiplicativeConvolutions.MeasurableFiniteAlphabetProduct

/-! The actual single-letter disintegration over a finite revealed
label, with a probability fallback only on zero-weight labels. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteCalendarFiberKernel

open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

variable {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
  [Fintype A] [Fintype L] [MeasurableSingletonClass A] [MeasurableSingletonClass L]

def atomFiber (g : A→L) (b : L) : Set A := g ⁻¹' {b}

def atomConditional (μ : Measure A) (g : A→L) (b : L) : Measure A :=
  if μ (atomFiber g b)=0 then μ else (μ (atomFiber g b))⁻¹ • μ.restrict (atomFiber g b)

instance atomConditional_probability (μ : Measure A) [IsProbabilityMeasure μ] (g : A→L) (b : L) :
    IsProbabilityMeasure (atomConditional μ g b) := by
  constructor
  unfold atomConditional
  split
  · exact measure_univ
  next hz =>
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top _ _)

def atomKernel (μ : Measure A) [IsProbabilityMeasure μ] (g : A→L) : Kernel L A where
  toFun := atomConditional μ g
  measurable' := measurable_of_countable _

instance atomKernel_markov (μ : Measure A) [IsProbabilityMeasure μ] (g : A→L) :
    IsMarkovKernel (atomKernel μ g) := ⟨fun _=>inferInstanceAs (IsProbabilityMeasure (atomConditional _ _ _))⟩

theorem atom_joint_mass (μ : Measure A) [IsProbabilityMeasure μ] (g : A→L) (a : A) (b : L) :
    (μ.map g) {b} * (atomKernel μ g b) {a} = (μ.map fun z=>(g z,z)) {(b,a)} := by
  have hg : Measurable g := measurable_of_countable g
  have hF : (fun z=>(g z,z)) ⁻¹' {(b,a)}={a}∩atomFiber g b := by
    ext z
    simp [atomFiber,Prod.mk.injEq,and_comm]
  rw [Measure.map_apply hg (measurableSet_singleton _),
    Measure.map_apply (show Measurable (fun z=> (g z,z)) from hg.prodMk measurable_id) (measurableSet_singleton _),hF]
  change μ (atomFiber g b)*atomConditional μ g b {a}=_
  have hle : μ ({a}∩atomFiber g b)≤μ (atomFiber g b) := measure_mono Set.inter_subset_right
  by_cases h : μ (atomFiber g b)=0
  · rw [h,zero_mul]
    exact (le_antisymm (show μ ({a}∩atomFiber g b)≤(0:ℝ≥0∞) from h ▸ hle) (zero_le _)).symm
  · rw [atomConditional,if_neg h,Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton _),
      smul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_mul]

end MultiplicativeConvolutions.FiniteCalendarFiberKernel
