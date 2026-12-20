import WeightedSpectrum.AffineCoding

/-! The finite symbol distribution, its iid extension, and the
probability of any Borel event after splitting off the first letter. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open MeasureTheory Finset Set

variable (S : System)

def symbolLaw (α : ℝ) : Measure S.Symbol :=
  Measure.sum fun e : S.Symbol =>
    ENNReal.ofReal (S.letterMass α (1-α) e.val) • Measure.dirac e

theorem symbolLaw_prob {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) :
    IsProbabilityMeasure (S.symbolLaw α) := by
  constructor
  rw [symbolLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  have h := S.letterMass_nonneg hα (sub_nonneg.mpr hβ)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => h e.val)]
  have he : (∑ e : S.Symbol, S.letterMass α (1-α) e.val) =
      ∑ e ∈ S.alphabet, S.letterMass α (1-α) e :=
    S.alphabet.sum_attach _
  rw [he, S.sum_mass, add_sub_cancel, ENNReal.ofReal_one]

theorem symbolLaw_singleton {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) (e : S.Symbol) :
    (S.symbolLaw α).real {e} = S.letterMass α (1-α) e.val := by
  rw [measureReal_def, symbolLaw, Measure.sum_apply _ (measurableSet_singleton e), tsum_fintype]
  simp [Measure.smul_apply, Set.indicator]
  exact S.letterMass_nonneg hα (sub_nonneg.mpr hβ) e.val

/-- The independent letters have the stated probabilities also on
events testing the complete infinite tail. -/
theorem source_decompose {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1)
    [IsProbabilityMeasure (S.symbolLaw α)]
    {U : Set S.Address} (hU : MeasurableSet U) :
    (streamLaw (S.symbolLaw α)).real U =
      ∑ e : S.Symbol, S.letterMass α (1-α) e.val *
        (streamLaw (S.symbolLaw α)).real {z | prependLetter (e,z) ∈ U} := by
  let p := S.symbolLaw α
  let V : S.Symbol → Set S.Address := fun e => {z | prependLetter (e,z) ∈ U}
  let W : S.Symbol → Set (S.Symbol × S.Address) := fun e => {e} ×ˢ V e
  have hp := prependLetter_preserving p
  have he : prependLetter ⁻¹' U = ⋃ e : S.Symbol, W e := by
    ext ⟨e,z⟩
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨e, rfl, hz⟩
    · intro hz
      obtain ⟨e', he', hz'⟩ := mem_iUnion.mp hz
      change e = e' at he'
      subst e'
      exact hz'
  have hm : ∀ e : S.Symbol, MeasurableSet (W e) := by
    intro e
    refine (measurableSet_singleton _).prod ?_
    exact (hp.measurable.comp (measurable_const.prodMk measurable_id)) hU
  have hd : Pairwise (Function.onFun Disjoint W) := by
    intro e e' h
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact h ((show z.1 = e from hz.1).symm.trans hz'.1)
  rw [← hp.measureReal_preimage hU.nullMeasurableSet, he, measureReal_iUnion_fintype hd hm]
  refine sum_congr rfl fun e _ => ?_
  rw [show W e = ({e} : Set S.Symbol) ×ˢ V e from rfl, measureReal_prod_prod,
    S.symbolLaw_singleton hα hβ]

end WeightedSpectrum.Affine.System
