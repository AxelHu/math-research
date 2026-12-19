import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite affine decompositions with a logarithmic duration. A normalized
linear part is allowed to be nonexpanding. -/

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Family (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  I : Type
  finite : Fintype I
  p : I → ℝ
  duration : I → ℝ
  U : I → V →L[ℝ] V
  b : I → V

attribute [instance] Family.finite

namespace Family

def atPoint (a : Family V) (i : a.I) (x : V) :=
  exp (-(a.duration i)) • (a.U i) x + a.b i

def unit (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Family V where
  I := Unit
  finite := inferInstance
  p := fun _ => 1
  duration := fun _ => 0
  U := fun _ => ContinuousLinearMap.id ℝ V
  b := fun _ => 0

def bind (a : Family V) (c : a.I → Family V) : Family V where
  I := Σ i : a.I, (c i).I
  finite := inferInstance
  p := fun ij => a.p ij.1 * (c ij.1).p ij.2
  duration := fun ij => a.duration ij.1 + (c ij.1).duration ij.2
  U := fun ij => (a.U ij.1).comp ((c ij.1).U ij.2)
  b := fun ij => a.atPoint ij.1 ((c ij.1).b ij.2)

theorem atPoint_bind (a : Family V) (c : a.I → Family V) (i : a.I) (j : (c i).I) (x : V) :
    (a.bind c).atPoint ⟨i,j⟩ x = a.atPoint i ((c i).atPoint j x) := by
  simp only [atPoint, bind, ContinuousLinearMap.comp_apply, map_add, map_smul,
    smul_add, smul_smul, neg_add, exp_add, add_assoc]


variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)}

structure Valid (a : Family V) (μ : Measure V) (K : Set (V →L[ℝ] Y)) : Prop where
  nonneg : ∀ i, 0 ≤ a.p i
  total : ∑ i, a.p i = 1
  contract : ∀ i, ‖a.U i‖ ≤ 1
  stable : ∀ i P, P ∈ K → P.comp (a.U i) ∈ K
  law : ∀ s, MeasurableSet s → μ.real s = ∑ i, a.p i * μ.real (a.atPoint i ⁻¹' s)

theorem measurable_atPoint (a : Family V) (i : a.I) : Measurable (a.atPoint i) := by
  apply Continuous.measurable
  exact (((a.U i).continuous.const_smul _).add continuous_const)

omit [BorelSpace V] in
theorem valid_unit (μ : Measure V) (K : Set (V →L[ℝ] Y)) : (unit V).Valid μ K where
  nonneg := fun _ => le_of_lt zero_lt_one
  total := by change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  contract := fun _ => ContinuousLinearMap.norm_id_le
  stable := by
    intro _ P hP
    change P.comp (ContinuousLinearMap.id ℝ V) ∈ K
    simpa using hP
  law := by
    intro s _
    have hf : (unit V).atPoint () = id := by ext; simp [atPoint, unit]
    change μ.real s = ∑ i : Unit, 1 * μ.real ((unit V).atPoint i ⁻¹' s)
    simp [hf]

end Family

end JointCap
