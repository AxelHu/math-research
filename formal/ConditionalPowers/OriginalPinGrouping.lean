import ConditionalPowers.OriginalPinProductNull
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalPinGrouping
variable {X Y B:Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
/-- Different positive restrictions of the different pin sources are normalized separately, not by replacing each restricted cylinder with a fresh unrestricted law. The product equals the joint rectangular restriction times exactly the product of those normalizers. -/
theorem scaled {s:ℕ} (m:Fin s→Measure X) [∀ i,IsFiniteMeasure (m i)] (U:Fin s→Set X) (c:Fin s→ℝ≥0):
    Measure.pi (fun i=>c i • (m i).restrict (U i))=(∏ i,(c i:ℝ≥0∞)) • (Measure.pi m).restrict (univ.pi U):=by
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq;intro R mr
  simp only [Measure.smul_apply,Measure.pi_pi,ENNReal.smul_def,smul_eq_mul,Finset.prod_mul_distrib]
/-- Lift separately normalized factors through a true coordinate regrouping. The resulting pin law satisfies BOTH dominance in the original common Fourier representation and the exact independent geometric marginal after the given pin maps. -/
theorem install {s:ℕ} (m:Fin s→Measure X) [∀ i,IsFiniteMeasure (m i)] (U:Fin s→Set X) (mU:∀ i,MeasurableSet (U i)) (c:Fin s→ℝ≥0)
    (A:B≃ᵐ(Fin s→X)) (ν:Measure B) (group:ν.map A=Measure.pi m) (F:Fin s→X→Y) (mf:∀ i,Measurable (F i)):
    let η:=Measure.pi (fun i=>c i • (m i).restrict (U i))
    let ν₀:=η.map A.symm
    ν₀≪ν ∧ ν₀.map A=η ∧ (∀ᵐ a ∂ν₀.map A,∀ i,a i∈U i) ∧
      ν₀.map (fun a i=>F i (A a i))=Measure.pi (fun i=>(c i • (m i).restrict (U i)).map (F i)):=by
  classical
  intro η ν₀
  have ma:Measurable (fun x:Fin s→X=>fun i=>F i (x i)):=measurable_pi_lambda _ fun i=>(mf i).comp (measurable_pi_apply i)
  have eq:ν₀.map A=η:=A.symm.map_symm_map
  have ac:η≪(Measure.pi m).restrict (univ.pi U):=by
    change Measure.pi _≪_;rw [scaled]
    intro N h;rw [Measure.smul_apply,h,smul_zero]
  refine ⟨?_,eq,?_,?_⟩
  · apply Measure.AbsolutelyContinuous.mk;intro N mn hn
    rw [A.symm.map_apply]
    apply (ac.trans Measure.restrict_le_self.absolutelyContinuous)
    rw [←group,A.map_apply]
    convert hn using 2
    ext b;change (A.symm (A b)∈N) ↔ b∈N;simp
  · rw [eq];filter_upwards [ac.ae_le (ae_restrict_mem (MeasurableSet.univ_pi mU))] with x hx
    exact fun i=>hx i (mem_univ _)
  · change ν₀.map ((fun x:Fin s→X=>fun i=>F i (x i)) ∘ A)=_
    rw [←Measure.map_map ma A.measurable,eq]
    exact Measure.pi_map_pi (fun i=>(mf i).aemeasurable)
#print axioms scaled
#print axioms install
end ConditionalPowers.OriginalPinGrouping
