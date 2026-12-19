import MultiplicativeConvolutions.KernelSmoothMixture
import Mathlib.Probability.Kernel.Composition.Prod

/-! Encode full calendar/posterior/independent-noise mixtures as measurable output kernels, retaining the true posterior law at each calendar. -/
noncomputable section
namespace MultiplicativeConvolutions.PosteriorMixtureKernel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {X Y Z V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]
def piece (κ : Kernel X Y) (ν : Measure Z) (T : (X×Y)×Z→V) : Kernel X V :=
  ((Kernel.id ×ₖ κ) ×ₖ Kernel.const X ν).map T
theorem piece_finite (κ : Kernel X Y) [IsFiniteKernel κ] (ν : Measure Z) [IsFiniteMeasure ν] (T : (X×Y)×Z→V) :
    IsFiniteKernel (piece κ ν T) := by unfold piece;infer_instance
theorem piece_apply (κ : Kernel X Y) [IsFiniteKernel κ] (ν : Measure Z) [IsFiniteMeasure ν] (T : (X×Y)×Z→V)
    (hT : Measurable T) (x : X) :
    piece κ ν T x=((κ x).prod ν).map (fun z=>T ((x,z.1),z.2)) := by
  rw [piece,Kernel.map_apply _ hT,Kernel.prod_apply,Kernel.const_apply,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
  nth_rw 1 [←Measure.map_id (μ:=ν)]
  rw [Measure.map_prod_map (κ x) ν measurable_prodMk_left measurable_id,Measure.map_map hT (measurable_prodMk_left.prodMap measurable_id)]
  rfl

theorem mixture (κ : Kernel X Y) [IsFiniteKernel κ] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Z)
    [IsFiniteMeasure ν] (T : (X×Y)×Z→V) (hT : Measurable T) :
    ((μ ⊗ₘ κ).prod ν).map T=piece κ ν T ∘ₘ μ := by
  refine Measure.ext_of_lintegral _ (fun f hf=>?_)
  rw [lintegral_map hf hT,lintegral_prod (fun z=>(f (T z))) (hf.comp hT).aemeasurable,Measure.lintegral_compProd (f:=fun p=>∫⁻ w,f (T (p,w)) ∂ν) (hf.comp hT).lintegral_prod_right']
  rw [Measure.comp_eq_comp_const_apply,Kernel.lintegral_comp _ _ _ hf,Kernel.const_apply]
  apply lintegral_congr
  intro x
  rw [piece_apply κ ν T hT,lintegral_map (g:=fun z : Y×Z=>T ((x,z.1),z.2)) hf (hT.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))]
  exact (lintegral_prod _ (hf.comp (hT.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aemeasurable).symm
end MultiplicativeConvolutions.PosteriorMixtureKernel
