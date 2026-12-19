import ConditionalPowers.OriginalStarCover
import ConditionalPowers.OriginalGraphSetPass
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalStarCoincidences
open OriginalStarCover FibreMeasure
variable {X Y:Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Pins need not have the same law as the centre. Exact positive dimension of the actual image law excludes all pin/centre coincidences, even if some pin law has atoms. -/
theorem full {s:ℕ} (ν:Measure (Fin s→X)) [IsFiniteMeasure ν] (ξ:Measure X) [IsFiniteMeasure ξ] (O:Set X) (op:IsOpen O)
    (G:X→Y) (mg:Measurable G) (T:Fin s→X→X) (mT:∀ i,Measurable (T i)) (t:ℝ) (pos:0<t) (ed:exactLocal ((ξ.restrict O).map G) t)
    (pin:∀ᵐ a ∂ν,∀ i,T i (a i)∈O):∀ᵐ q ∂ν.prod (ξ.restrict O),q∈separated O G T:=by
  let ρ:=(ξ.restrict O).map G
  letI:NoAtoms ρ:=OriginalGraphSetPass.noAtoms _ ed pos
  have separate (i:Fin s):∀ᵐ q ∂ν.prod (ξ.restrict O),G q.2≠G (T i (q.1 i)):=by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (mg.comp measurable_snd) (mg.comp ((mT i).comp ((measurable_pi_apply i).comp measurable_fst)))).compl)).mpr
    apply ae_of_all;intro a
    have avoid:∀ᵐ y ∂ρ,y≠G (T i (a i)):=measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    exact ae_of_ae_map mg.aemeasurable avoid
  have atPin:∀ᵐ q ∂ν.prod (ξ.restrict O),∀ i,T i (q.1 i)∈O:=Measure.quasiMeasurePreserving_fst.ae pin
  have atCentre:∀ᵐ q ∂ν.prod (ξ.restrict O),q.2∈O:=Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem op.measurableSet)
  filter_upwards [atPin,atCentre,ae_all_iff.mpr separate] with q p c z
  exact ⟨c,fun i=>⟨p i,z i⟩⟩
#print axioms full
end ConditionalPowers.OriginalStarCoincidences
