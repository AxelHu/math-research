import ConditionalPowers.ConditionalTail
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Regular conditional laws on coding space and the density formula
for the conditional probability of a stopped cylinder. -/
namespace ConditionalPowers.ConditionalKernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] [MeasurableSpace Y]

/-- The restriction of the address law to a measurable event pushes
forward to the observation law with density the event's conditional
probability. This is an identity for the actual conditional kernel. -/
theorem map_restrict_eq_withDensity_condDistrib (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → Y} (hF : Measurable F) {S : Set Ω} (hS : MeasurableSet S) :
    (μ.restrict S).map F =
      (μ.map F).withDensity (fun y => condDistrib id F μ y S) := by
  ext U hU
  rw [Measure.map_apply hF hU, Measure.restrict_apply (hU.preimage hF),
    withDensity_apply _ hU, ←Measure.compProd_apply_prod hU hS,
    compProd_map_condDistrib (by fun_prop : AEMeasurable (id : Ω → Ω) μ),
    Measure.map_apply (hF.prodMk measurable_id) (hU.prod hS),mk_preimage_prod]
  rfl

/-- For an observation density and a restricted pushforward density,
the actual conditional cylinder probability is their ratio.
The exceptional zero-density set is null for the observation law. -/
theorem condDistrib_density_formula (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → Y} (hF : Measurable F) {S : Set Ω} (hS : MeasurableSet S)
    (base : Measure Y) [SigmaFinite base] (g gS : Y → ℝ≥0∞)
    (hg : Measurable g) (hgS : Measurable gS)
    (hm : μ.map F = base.withDensity g)
    (hP : (μ.restrict S).map F = base.withDensity gS) :
    ∀ᵐ y ∂μ.map F, g y ≠ 0 ∧ g y ≠ ∞ ∧ condDistrib id F μ y S = gS y/g y := by
  have hκ := Kernel.measurable_coe (condDistrib id F μ) hS
  have he : base.withDensity (fun y => g y * condDistrib id F μ y S) =
      base.withDensity gS := by
    change base.withDensity (g * fun y => condDistrib id F μ y S) = base.withDensity gS
    rw [withDensity_mul base hg hκ, ←hm, ←map_restrict_eq_withDensity_condDistrib μ hF hS, hP]
  have hf : ∀ᵐ y ∂base, g y ≠ ∞ := by
    have hInt : (∫⁻ y, g y ∂base) ≠ ∞ := by
      rw [←setLIntegral_univ,←withDensity_apply g MeasurableSet.univ,←hm]
      exact measure_ne_top _ _
    exact ae_lt_top hg hInt |>.mono fun _ hy => hy.ne
  have he' := (withDensity_eq_iff_of_sigmaFinite (hg.mul hκ).aemeasurable hgS.aemeasurable).mp he
  rw [hm,ae_withDensity_iff hg]
  filter_upwards [hf,he'] with y hy he hy0
  exact ⟨hy0,hy,(ENNReal.eq_div_iff hy0 hy).mpr he⟩

/-- The disintegration of the joint law transports any almost-everywhere
address property depending measurably on the observed value; no
conditional independence is assumed. -/
theorem ae_condDistrib_of_address (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → Y} (hF : Measurable F) (P : Y → Ω → Prop)
    (hP : MeasurableSet {p : Y × Ω | P p.1 p.2})
    (h : ∀ᵐ x ∂μ, P (F x) x) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ x ∂condDistrib id F μ y, P y x := by
  have hπm : Measurable (fun x : Ω => (F x,x)) := hF.prodMk measurable_id
  have hπ : ∀ᵐ p ∂μ.map (fun x => (F x,x)), P p.1 p.2 :=
    (ae_map_iff hπm.aemeasurable hP).2 h
  change (∀ᵐ p ∂μ.map (fun x => (F x,id x)), P p.1 p.2) at hπ
  rw [←compProd_map_condDistrib (X:=F) (by fun_prop : AEMeasurable (id : Ω → Ω) μ)] at hπ
  exact Measure.ae_ae_of_ae_compProd hπ

/-- All addresses in a conditional law give the prescribed observation,
outside a null set of parameters. -/
theorem ae_condDistrib_fibre [MeasurableEq Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → Y} (hF : Measurable F) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ x ∂condDistrib id F μ y, F x = y := by
  apply ae_condDistrib_of_address μ hF (fun y x => F x = y)
  · exact measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- Conditioning the full-law tail bound provides a countable
exhaustion by good-address pieces in almost every fibre. -/
theorem ae_condDistrib_eventually_good (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → Y} (hF : Measurable F) (Bad : ℕ → Set (Y × Ω))
    (hBad : ∀ n, MeasurableSet (Bad n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (F x,x) ∉ Bad n) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ x ∂condDistrib id F μ y,
      ∃ m : ℕ, ∀ n ≥ m, (y,x) ∉ Bad n := by
  apply ae_condDistrib_of_address μ hF (fun y x => ∃ m : ℕ, ∀ n ≥ m, (y,x) ∉ Bad n)
  · change MeasurableSet {p : Y × Ω | ∃ m : ℕ, ∀ n ≥ m, p ∉ Bad n}
    simp only [setOf_exists, setOf_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (hBad n).compl
  · exact h.mono fun _ hx => Filter.eventually_atTop.mp hx

end ConditionalPowers.ConditionalKernel
