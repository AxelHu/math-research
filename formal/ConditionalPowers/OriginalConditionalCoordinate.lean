import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory ENNReal
namespace ConditionalPowers.OriginalConditionalCoordinate
variable {S Y A B:Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
/-- Relabeling observed values by a bimeasurable bijection leaves the
conditional source law itself unchanged, at the corresponding value. -/
theorem transport (μ:Measure S) [IsFiniteMeasure μ] (G:S→Y) (mg:Measurable G) (F:S→A) (mf:Measurable F) (e:A≃ᵐB):
    ∀ᵐ b ∂μ.map (e ∘ F),condDistrib G (e ∘ F) μ b=condDistrib G F μ (e.symm b):=by
  let κ:=condDistrib G F μ
  let ker':=κ.comap e.symm e.symm.measurable
  have dist:μ.map (e ∘ F)=(μ.map F).map e:=(Measure.map_map e.measurable mf).symm
  have eq:((μ.map F).map e) ⊗ₘ ker' = ((μ.map F) ⊗ₘ κ).map (Prod.map e id):=by
    ext s hs
    have m:Measurable (Prod.map e (id:Y→Y)):=e.measurable.prodMap measurable_id
    rw [Measure.compProd_apply hs,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable,
      Measure.map_apply m hs,Measure.compProd_apply (hs.preimage m)]
    apply lintegral_congr;intro a
    change κ (e.symm (e a)) _=κ a _
    rw [e.symm_apply_apply];rfl
  have laws:μ.map (fun z=>(e (F z),G z))=μ.map (e ∘ F) ⊗ₘ ker':=by
    rw [dist,eq,compProd_map_condDistrib mg.aemeasurable,Measure.map_map (e.measurable.prodMap measurable_id) (mf.prodMk mg)]
    rfl
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (e.measurable.comp mf) mg laws
/-- Transfer also holds for properties whose measurability has not been
established, including exact dimensionality. -/
theorem property (μ:Measure S) [IsFiniteMeasure μ] (G:S→Y) (mg:Measurable G) (F:S→A) (mf:Measurable F)
    (e:A≃ᵐB) (Q:Measure Y→Prop) (h:∀ᵐ a ∂μ.map F,Q (condDistrib G F μ a)):
    ∀ᵐ b ∂μ.map (e ∘ F),Q (condDistrib G (e ∘ F) μ b):=by
  have back:∀ᵐ b ∂μ.map (e ∘ F),Q (condDistrib G F μ (e.symm b)):=by
    rw [←Measure.map_map e.measurable mf,←e.map_ae]
    change ∀ᵐ a ∂μ.map F,Q (condDistrib G F μ (e.symm (e a)))
    simpa only [e.symm_apply_apply] using h
  filter_upwards [back,transport μ G mg F mf e] with b hb eq;exact eq.symm ▸ hb
#print axioms transport
#print axioms property
end ConditionalPowers.OriginalConditionalCoordinate
