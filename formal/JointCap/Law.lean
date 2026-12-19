import JointCap.Stop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Map

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Family

variable {I : Type} [Fintype I]

def system (p r : I → ℝ) (U : I → V →L[ℝ] V) (b : I → V) : Family V where
  I := I
  finite := inferInstance
  p := p
  duration := fun i => -log (r i)
  U := U
  b := b

theorem system_atPoint {p r : I → ℝ} {U : I → V →L[ℝ] V} {b : I → V}
    (hr : ∀ i, 0 < r i) (i : I) :
    (system p r U b).atPoint i = (fun x => r i • U i x + b i) := by
  funext x
  simp only [atPoint, system, neg_neg, exp_log (hr i)]

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)}

theorem valid_system [IsProbabilityMeasure μ] {p r : I → ℝ} {U : I → V →L[ℝ] V} {b : I → V}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hr : ∀ i, 0 < r i)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hs : ∀ i P, P ∈ K → P.comp (U i) ∈ K)
    (hl : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i • U i x + b i)) :
    (system p r U b).Valid μ K := by
  refine ⟨hp,ht,hu,hs,?_⟩
  intro s hmeas
  let f := (system p r U b).atPoint
  have hf (i : I) : Measurable (f i) := measurable_atPoint _ _
  have hm : μ = ∑ i : I, ENNReal.ofReal (p i) • μ.map (f i) := by
    simpa only [f, system_atPoint hr] using hl
  change (μ s).toReal = ∑ i : I, p i * μ.real (f i ⁻¹' s)
  have he := congrArg (fun ν : Measure V => ν s) hm
  change μ s = _ at he
  simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply (hf _) hmeas] at he
  rw [he, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp i)]; rfl)
  · intro i _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end Family

end JointCap
