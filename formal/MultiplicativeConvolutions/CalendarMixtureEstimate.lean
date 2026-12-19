import MultiplicativeConvolutions.PosteriorMixtureKernel
import MultiplicativeConvolutions.MarkovBandNorm
import MultiplicativeConvolutions.FullBandDiscard
import MultiplicativeConvolutions.CalendarDiscardBudget
/-! Two separate costs at a fixed representative: whole bad calendars and partial posterior deletions. Only the genuine complete kernel is averaged as the representative varies. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarMixtureEstimate
open MeasureTheory ProbabilityTheory Filter Set
open MultiplicativeConvolutions.KernelSmoothMixture MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.PosteriorMixtureKernel MultiplicativeConvolutions.MarkovBandNorm
open MultiplicativeConvolutions.FullBandDiscard MultiplicativeConvolutions.CalendarDiscardBudget
open MultiplicativeConvolutions.AverageBadBand
open scoped ENNReal ProbabilityTheory
variable {X Y U Z V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem fixed_representative (P : Measure X) [IsProbabilityMeasure P] (g : X→Y) (hg : Measurable g)
    (Q : Measure Y) [IsProbabilityMeasure Q] (hQ : P.map g=Q)
    (κ : Kernel Y U) [IsMarkovKernel κ] (ν : Measure Z) [IsProbabilityMeasure ν] (T : (Y×U)×Z→V) (hT : Measurable T)
    {f : V→ℂ} (hf : Continuous f) (hi : Integrable f) {M : ℝ} (hM : ∀ x,‖f x‖≤M)
    (G : Set (Y×U)) (hG : MeasurableSet G) (E : Set X) (hE : MeasurableSet E)
    {D H : ℝ} (hH : 0≤H) (hD : (∫⁻ cal,κ cal {y | (cal,y)∉G} ∂Q).toReal≤D)
    (hGood : ∀ x∉E,bandNorm ((((κ (g x)).restrict {y | (g x,y)∈G}).prod ν).map (fun p=>T ((g x,p.1),p.2))) f≤H) :
    bandNorm (((Q ⊗ₘ κ).prod ν).map T) f≤H+(∫ y,‖f y‖)*D+(∫ y,‖f y‖)*P.real E := by
  let K:=piece κ ν T
  haveI : IsMarkovKernel K := by dsimp [K,piece];exact Kernel.IsMarkovKernel.map _ hT
  let L (x:X):=bandNorm (K (g x)) f
  let d (x:X):=MultiplicativeConvolutions.CalendarDiscardBudget.price κ G (g x)
  let B:=∫ y,‖f y‖
  have hB : 0≤B:=integral_nonneg fun _=>norm_nonneg _
  have hL : Integrable L P:=by
    apply Integrable.of_bound ((measurable_norm K hf).comp hg).aestronglyMeasurable B
    apply Eventually.of_forall;intro x
    change ‖bandNorm (K (g x)) f‖≤B
    rw [Real.norm_of_nonneg (show 0≤bandNorm (K (g x)) f from integral_nonneg fun _=>norm_nonneg _)]
    exact norm_cap _ hf hi
  have he (x:X) (hx:x∉E) : L x≤H+B*d x:=by
    have hS:=measurable_prodMk_left (x:=g x) hG
    let T' (p : U×Z):=T ((g x,p.1),p.2)
    have hm : Measurable T':=hT.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have ha := count_restricted (κ (g x)) ν _ hS T' hm hf hi hM
    change bandNorm (piece κ ν T (g x)) f≤_
    rw [piece_apply κ ν T hT]
    exact ha.trans (add_le_add (hGood x hx) (by change d x*B≤B*d x;rw [mul_comm]))
  have hA:=average_bound P hL (price_integrable κ hG g hg P) (fun _=> ENNReal.toReal_nonneg)
    hB hH E hE (fun _=>norm_cap _ hf hi) he
  rw [mixture κ Q ν T hT]
  refine (average K Q hf hi hM).trans ?_
  rw [←hQ,integral_map hg.aemeasurable (measurable_norm K hf).aestronglyMeasurable]
  have hd : (∫ x,d x ∂P)≤D:=(price_integral κ P g hg hG Q hQ).le.trans hD
  exact hA.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hB)) le_rfl)
end MultiplicativeConvolutions.CalendarMixtureEstimate
