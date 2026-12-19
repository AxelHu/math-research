import ConditionalPowers.OriginalGraphSetPass
import Mathlib.Tactic
noncomputable section
open MeasureTheory Function Set
namespace ConditionalPowers.OriginalDistinctPins
open FibreMeasure OriginalGraphFiniteStep OriginalGraphSetPass
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem distinct (μ:Measure E) [IsProbabilityMeasure μ] [NoAtoms μ] (a:ℕ):∀ᵐ p ∂config μ a,Injective p:=by
  cases a with
  | zero=>exact ae_of_all _ fun _ _ _ _=>Subsingleton.elim _ _
  | succ a=>
    have pair (i j:Fin (a+1)) (h:j≠i):∀ᵐ p ∂config μ (a+1),p j≠p i:=by
      obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq h
      let π:=Measure.pi (fun _:Fin a=>μ)
      have joint:∀ᵐ z ∂μ.prod π,z.2 l≠z.1:=by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((measurable_pi_apply l).comp measurable_snd) measurable_fst).compl).mpr
        exact ae_of_all _ (fun x=>Measure.ae_eval_ne (fun _:Fin a=>μ) l x)
      exact (measurePreserving_piFinSuccAbove (fun _:Fin (a+1)=>μ) i).quasiMeasurePreserving.ae joint
    have all:∀ᵐ p ∂config μ (a+1),∀ i j:Fin (a+1),j≠i → p j≠p i:=by
      apply ae_all_iff.mpr;intro i;apply ae_all_iff.mpr;intro j
      by_cases h:j≠i
      · exact (pair i j h).mono fun _ hp _=>hp
      · exact ae_of_all _ fun _ hh=>(h hh).elim
    exact all.mono fun _ h i j eq=>by by_contra ne;exact h j i ne eq
#print axioms distinct
end ConditionalPowers.OriginalDistinctPins
