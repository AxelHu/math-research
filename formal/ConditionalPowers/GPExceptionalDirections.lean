import ConditionalPowers.GPProductPlanes
import ConditionalPowers.GPDirectionOperator
import ConditionalPowers.GPScalarSlices
import ConditionalPowers.GPExceptionalTopology
import ConditionalPowers.GPAngleBound

/-! The complete exceptional loci in the direction circle for the
given planar system. A broader exceptional set also controls slices. -/

noncomputable section
set_option maxHeartbeats 980000
namespace ConditionalPowers.GPExceptionalDirections

open Set Function MeasureTheory ProbabilityTheory Filter GaussianPins
open scoped ENNReal
open OriginalGPDarkLaw OriginalGPRotations OriginalSharpGP FibreMeasure
open GPScalarSlices GPExceptionalTopology GPDirectionOperator

def exactSlice (v : Circle) (y : ℝ) : Prop :=
  exactLocal (condDistrib id (project v) tiny.natural y) (exponent-1) ∧
  dimH (slice v y) = ENNReal.ofReal (exponent-1)

def regular (v : Circle) : Prop :=
  sigma v ≪ volume ∧
  0 < volume (N v) ∧
  essSup (fun y => dimH (slice v y)) volume = ENNReal.ofReal (exponent-1) ∧
  (∀ᵐ y ∂sigma v, exactSlice v y) ∧
  0 < volume {y | exactSlice v y}

def exceptional : Set Circle := {v | ¬ regular v}

/-- Coarea in a single arbitrary direction includes singular directions. -/
theorem upper (v : Circle) :
    ∀ᵐ y ∂volume, dimH (slice v y) ≤ ENNReal.ofReal (exponent-1) := by
  have lip : LocallyLipschitzOn tiny.attractor (P v) := by
    intro x _
    exact ⟨_,univ,Filter.univ_mem,(P v).lipschitz.lipschitzOnWith⟩
  have h := OriginalPlaneCoarea.upper (Module.finrank_self ℝ) tiny.attractor (P v) lip
  rw [GPScalarSlices.size,Nat.cast_one,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ zero_le_one] at h
  exact (ENNReal.ae_le_essSup (μ:=volume) (fun y => dimH (slice v y))).mono
    fun _ hy => hy.trans h

/-- Zero projected length forces the geometric slices to be empty for
Lebesgue-almost every value, despite full projected Hausdorff dimension. -/
theorem null_slices {v : Circle} (hv : v ∈ thin) :
    essSup (fun y => dimH (slice v y)) volume = 0 := by
  have outside : ∀ᵐ y ∂volume, y ∉ N v :=
    ae_iff.mpr (by simpa using (show volume (N v) = 0 from hv))
  apply le_antisymm _ bot_le
  apply essSup_le_of_ae_le
  filter_upwards [outside] with y hy
  have eq : slice v y = ∅ := eq_empty_of_forall_notMem fun z h => hy ⟨z,h.1,h.2⟩
  rw [eq,dimH_empty]
  exact le_rfl

theorem good (v : Circle)
    (h : OriginalPlaneSetPassage.Good tiny.natural (exponent-1) (line v)) :
    regular v := by
  have law := relabel v h
  have ac : sigma v ≪ volume := law.1
  obtain ⟨positive,limit⟩ := sets v law
  have localSlice : ∀ᵐ y ∂sigma v, exactSlice v y := slices v law
  refine ⟨ac,positive,limit,localSlice,pos_iff_ne_zero.mpr ?_⟩
  intro zero
  have mass : sigma v {y | exactSlice v y} = 1 := by
    rw [← measure_univ (μ:=sigma v)]
    exact measure_congr (eventuallyEq_univ.mpr localSlice)
  exact one_ne_zero (mass.symm.trans (ac zero))

theorem inclusion_singular : singular ⊆ exceptional :=
  fun v h regular => (dichotomy v).mp h regular.1

/-- The inverse estimate is local on the direction circle to account
for the two signs specifying the same line. -/
theorem bound : dimH exceptional = 0 := by
  obtain ⟨E,zero,g⟩ := GPProductPlanes.operators
  have sub : exceptional ⊆ op ⁻¹' E := by
    intro v hv
    by_contra h
    exact hv (good v (g (line v) (rank v) h))
  exact le_antisymm ((dimH_mono sub).trans ((inverse_bound E).trans_eq zero)) bot_le

theorem zero_length : Dense thin ∧ IsGδ thin ∧ dimH thin = 0 := by
  have sub := inclusion.trans inclusion_singular
  exact ⟨GPSharpness.residual.1.mono recurrence,thin_gdelta,
    le_antisymm ((dimH_mono sub).trans_eq bound) bot_le⟩

theorem singular_law : Dense singular ∧ IsGδ singular ∧ dimH singular = 0 := by
  exact ⟨zero_length.1.mono inclusion,singular_gdelta,
    le_antisymm ((dimH_mono inclusion_singular).trans_eq bound) bot_le⟩

theorem angular : dimH (Circle.exp ⁻¹' exceptional) = 0 ∧
    ∀ᵐ θ : ℝ, regular (Circle.exp θ) := by
  refine ⟨le_antisymm ((GPAngleBound.dimension _).trans_eq bound) bot_le,?_⟩
  exact ae_iff.mpr (GPAngleBound.null bound)

end ConditionalPowers.GPExceptionalDirections
