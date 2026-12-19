import MultiplicativeConvolutions.MarkovBandNorm
import MultiplicativeConvolutions.PosteriorMixtureKernel
/-! Average the full image band over original representatives and charge a correlated bad event its real product probability, not its worst conditional probability. -/
noncomputable section
namespace MultiplicativeConvolutions.PhysicalRepresentativeAverage
open MeasureTheory ProbabilityTheory Set Filter
open MultiplicativeConvolutions.MarkovBandNorm
open scoped ProbabilityTheory ENNReal
variable {X Y Ω V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def outputKernel (Q : Measure Y) (T : X×Y→V) : Kernel X V := (Kernel.id ×ₖ Kernel.const X Q).map T
theorem original_average (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (L : Measure Ω) [IsProbabilityMeasure L] (T : X×Y→V) (hT : Measurable T)
    (Bad : Set (X×Ω)) (hB : MeasurableSet Bad) {f : V→ℂ} (hf : Continuous f) (hi : Integrable f)
    {M : ℝ} (hM : ∀ x,‖f x‖≤M) {H B : ℝ}
    (hlocal : ∀ᵐ x ∂P,bandNorm (Q.map (fun y=>T (x,y))) f≤H+B*L.real (Prod.mk x ⁻¹' Bad)) :
    bandNorm ((P.prod Q).map T) f≤H+B*(P.prod L).real Bad := by
  let κ:=outputKernel Q T
  haveI hm : IsMarkovKernel κ:=by dsimp [κ,outputKernel];exact Kernel.IsMarkovKernel.map _ hT
  have hp (x : X) : κ x=Q.map (fun y=>T (x,y)):=by
    rw [show κ=(Kernel.id ×ₖ Kernel.const X Q).map T from rfl,Kernel.map_apply _ hT,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have he : (P.prod Q).map T=κ ∘ₘ P:=by
    refine Measure.ext_of_lintegral _ (fun g hg=>?_ )
    rw [lintegral_map hg hT,lintegral_prod (fun z=>g (T z)) (hg.comp hT).aemeasurable,Measure.comp_eq_comp_const_apply,
      Kernel.lintegral_comp _ _ _ hg,Kernel.const_apply]
    apply lintegral_congr;intro x
    rw [hp,lintegral_map (g:=fun y=>T (x,y)) hg (hT.comp measurable_prodMk_left)]
  let d (x:X):=L.real (Prod.mk x ⁻¹' Bad)
  have hd : Measurable d:=(measurable_measure_prodMk_left (ν:=L) hB).ennreal_toReal
  have hdi : Integrable d P:=Integrable.of_bound hd.aestronglyMeasurable 1 (Eventually.of_forall (fun x=>by
    change ‖L.real _‖≤1;rw [Real.norm_of_nonneg measureReal_nonneg];exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ))
  have hreal : (∫ x,d x ∂P)=(P.prod L).real Bad:=by
    rw [measureReal_def,Measure.prod_apply hB]
    exact integral_toReal (measurable_measure_prodMk_left hB).aemeasurable (Eventually.of_forall (fun _=>measure_lt_top _ _))
  calc
    _ ≤ ∫ x,bandNorm (κ x) f ∂P:=he ▸ average κ P hf hi hM
    _ ≤ ∫ x,H+B*d x ∂P:=integral_mono_ae (norm_integrable κ P hf hi) ((integrable_const H).add (hdi.const_mul B))
      (hlocal.mono (fun x hx=>by change bandNorm (κ x) f≤_;rw [hp];exact hx))
    _ = _:=by rw [integral_add (integrable_const H) (hdi.const_mul B),integral_const_mul,integral_const,probReal_univ,one_smul,hreal]
end MultiplicativeConvolutions.PhysicalRepresentativeAverage
