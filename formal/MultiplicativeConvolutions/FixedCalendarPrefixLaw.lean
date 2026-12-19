import MultiplicativeConvolutions.FinitePosteriorTable
import MultiplicativeConvolutions.DependentStoppedCalendarLaw
import MultiplicativeConvolutions.UnitPrefixCenterEntropy
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Projecting the infinite independent path and its full-calendar
posterior onto fixed-depth prefixes gives exactly the finite table;
averaging any finite-prefix statistic against all calendars is therefore
a finite weighted sum. -/
noncomputable section
namespace MultiplicativeConvolutions.FixedCalendarPrefixLaw
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open scoped Classical ENNReal
variable {I : Type*} [Fintype I] {X L : I→Type*}
    [∀ i,Fintype (X i)] [∀ i,Fintype (L i)] [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (L i)]
    [∀ i,MeasurableSingletonClass (X i)] [∀ i,MeasurableSingletonClass (L i)]
    (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,X i→L i)

omit [∀ i,Fintype (X i)] [∀ i,MeasurableSingletonClass (X i)] in
theorem pre_map (η : ∀ p : I×ℕ,Measure (X p.1)) [∀ p,IsProbabilityMeasure (η p)] (n : I→ℕ) :
    (Measure.infinitePi η).map (pre n)=Measure.pi (fun p : Σ i,Fin (n i)=>η (p.1,p.2.val)) := by
  have he : Prod.fst ∘ (fun x : Flat X=>(pre n x,rest n x))=pre n := rfl
  rw [←he,←Measure.map_map measurable_fst ((measurable_pre n).prodMk (measurable_rest n)),
    dependent_split_all_arms,Measure.map_fst_prod,measure_univ,one_smul,Measure.infinitePi_eq_pi]

omit [∀ i,Fintype (L i)] [∀ i,MeasurableSingletonClass (L i)] in
theorem prefix_prior_map (n : I→ℕ) :
    (priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)).map (pre n)=
      Measure.pi (fun p : Σ i,Fin (n i)=>(μ p.1).map (g p.1)) := by
  letI (i : I) : IsProbabilityMeasure ((μ i).map (g i)) := Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  exact pre_map (fun p : I×ℕ=>(μ p.1).map (g p.1)) n

theorem posterior_pre (n : I→ℕ) (c : Flat L) :
    (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c).map (pre n)=
      Measure.pi (fun p : Σ i,Fin (n i)=>atomKernel (μ p.1) (g p.1) (pre n c p)) :=
  pre_map (fun p : I×ℕ=>atomKernel (μ p.1) (g p.1) (c p)) n

theorem average_prefix (n : I→ℕ) (f : Prefix n L→ℝ) :
    (∫ c,f (pre n c) ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1))=
      ∑ z,prior (fun p : Σ i,Fin (n i)=>μ p.1) (fun p=>g p.1) z*f z := by
  let Q := priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  letI (i : I) : IsProbabilityMeasure ((μ i).map (g i)) := Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let R := Measure.pi (fun p : Σ i,Fin (n i)=>(μ p.1).map (g p.1))
  have he : Q.map (pre n)=R := prefix_prior_map μ g n
  have hI : Integrable f R := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    exact Eventually.of_forall (fun z=>Finset.single_le_sum (fun w _=>norm_nonneg (f w)) (Finset.mem_univ z))
  rw [←integral_map (measurable_pre n).aemeasurable (measurable_of_countable f).aestronglyMeasurable,he,integral_fintype hI]
  apply Finset.sum_congr rfl;intro z _
  rw [smul_eq_mul]
  congr 1
  change (R {z}).toReal=_
  rw [show R {z}=∏ j,((μ j.1).map (g j.1)) {z j} from Measure.pi_singleton _ _,ENNReal.toReal_prod]
  rfl
end MultiplicativeConvolutions.FixedCalendarPrefixLaw
